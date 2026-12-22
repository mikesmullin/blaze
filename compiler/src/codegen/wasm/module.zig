//! A WebAssembly module for wasm32-unknown-unknown: one memory with the stack below the data, so that a stack that
//! grows too far traps, one table of the functions that something points to, and what the crates export.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const general = @import("../../fast/general.zig").general;
const work_pool = @import("../../fast/work_pool.zig");
const function = @import("function.zig");
const helpers = @import("helpers.zig");
const A = std.mem.Allocator;
const S = []const u8;
const NONE = ssa.NONE;
const Bytes = std.ArrayList(u8);
pub const Helper = helpers.Helper;
pub const Error = function.Error || error{ InvalidThreadLocal, WorkerPoolUnavailable, ImageTooLarge, InvalidExport };

const page = 1 << 16;
/// What rustc says of this target too.
const features = [_]S{ "bulk-memory", "multivalue", "mutable-globals", "nontrapping-fptoint", "reference-types", "sign-ext" };
const stack = 16 * page;

pub const Symbol = union(enum) { unused, instruction: u8, copy, fill, size, grow, helper: Helper, import, place: u32 };
pub const Import = struct { symbol: u32, type: u32 };
pub const Export = struct { name: S, function: ssa.FnId };
/// The function without code, or null if the fault is in no function, and what it needs.
pub const Fault = struct { function: ?ssa.FnId = null, symbol: ?S = null };

pub const Context = struct {
    module: *const ssa.Module,
    /// The module's, then the helpers.
    functions: []const *const ssa.Function,
    rodata: u32 = 0,
    globals: u32 = 0,
    helpers: std.EnumMap(Helper, u32) = .{},
    symbols: []Symbol,
    imports: []const Import = &.{},
    import_ids: std.AutoHashMapUnmanaged(Import, u32) = .empty,
    /// By function: its place in the table, or zero.
    slots: []u32,
    /// By function of the module: the call that is all it does. Its callers make that call themselves, as code that
    /// looks for the import in the function that calls such a wrapper expects.
    forwards: []const ?u32 = &.{},
    /// Those that nothing outside can call.
    unused: std.DynamicBitSetUnmanaged = .{},
    types: std.StringArrayHashMapUnmanaged(void) = .empty,

    pub fn slot(c: *const Context, id: ssa.FnId) u32 {
        return c.slots[id];
    }
    pub fn place(c: *const Context, symbol: u32) ?u32 {
        return switch (c.symbols[symbol]) {
            .place => |at| at,
            else => null,
        };
    }
    pub fn import(c: *const Context, symbol: u32, t: u32) ?u32 {
        return c.import_ids.get(.{ .symbol = symbol, .type = t });
    }
    /// The type that the call `i` of `f` expects of its callee.
    pub fn typeOf(c: *const Context, f: *const ssa.Function, i: usize) function.Error!u32 {
        var buffer: [96]u8 = undefined;
        return @intCast(c.types.getIndex(try called(&buffer, f, i)) orelse return error.UnsupportedOp);
    }
};

fn spell(buffer: *[96]u8, params: []const ssa.IrType, result: ssa.IrType) function.Error!S {
    buffer[0] = 0x60;
    buffer[1] = @intCast(params.len);
    for (params, buffer[2..][0..params.len]) |t, *to| to.* = @backingInt(try function.passed(t));
    const rest = buffer[2 + params.len ..];
    const count: u8 = if (result == .void) 0 else if (result == .pair64) 2 else 1;
    rest[0] = count;
    for (rest[1..][0..count]) |*to| to.* = @backingInt(if (count == 2) function.Class.i64 else try function.passed(result));
    return buffer[0 .. 3 + params.len + count];
}

fn called(buffer: *[96]u8, f: *const ssa.Function, i: usize) function.Error!S {
    const types = f.insts.items(.ty);
    const args = f.physicalArgs(i);
    var params: [ssa.MAX_PARAMS]ssa.IrType = undefined;
    for (args, params[0..args.len]) |v, *t| t.* = types[v];
    return spell(buffer, params[0..args.len], types[i]);
}

pub const CompiledModule = struct {
    context: Context,
    arena: std.heap.ArenaAllocator,
    types: []const u32 = &.{},
    bodies: []const S = &.{},
    /// Slots of the table from one on.
    table: []const ssa.FnId = &.{},
    end: u32 = 0,
    fn_byte_offsets: std.ArrayList(u32) = .empty,
    names: []const S = &.{},
    exports: []const Export = &.{},

    pub fn deinit(c: *CompiledModule, _: A) void {
        c.arena.deinit();
    }

    /// `entry` runs when the module is instantiated, if there is one.
    pub fn emit(c: *const CompiledModule, gpa: A, start: ?ssa.FnId) ![]u8 {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();
        const m = c.context.module;
        const first: u32 = @intCast(c.context.imports.len);
        var out: Bytes = .empty;
        try out.appendSlice(a, "\x00asm\x01\x00\x00\x00");
        var b: Bytes = .empty;

        try number(a, &b, c.context.types.count());
        for (c.context.types.keys()) |t| try b.appendSlice(a, t);
        try section(a, &out, 1, &b);

        try number(a, &b, first);
        for (c.context.imports) |x| {
            const parsed = ssa.Import.parse(m.extern_syms.items[x.symbol]) catch return error.InvalidImport;
            try text(a, &b, parsed.library orelse "env");
            try text(a, &b, parsed.name);
            try b.append(a, 0);
            try number(a, &b, x.type);
        }
        if (first != 0) try section(a, &out, 2, &b);
        b.clearRetainingCapacity();

        try number(a, &b, c.types.len);
        for (c.types) |t| try number(a, &b, t);
        try section(a, &out, 3, &b);

        try b.appendSlice(a, &.{ 1, 0x70, 1 });
        for (0..2) |_| try number(a, &b, c.table.len + 1);
        try section(a, &out, 4, &b);

        const heap = std.mem.alignForward(u32, c.end, 16);
        try b.appendSlice(a, &.{ 1, 0 });
        try number(a, &b, std.math.divCeil(u32, heap, page) catch unreachable);
        try section(a, &out, 5, &b);

        try b.append(a, 3);
        for ([_]u32{ stack, heap, c.end }, 0..) |at, i| {
            try b.appendSlice(a, &.{ 0x7f, @intFromBool(i == 0), 0x41 });
            try function.signed(a, &b, at);
            try b.append(a, 0x0b);
        }
        try section(a, &out, 6, &b);

        try number(a, &b, c.exports.len + 4);
        for ([_]S{ "memory", "__indirect_function_table", "__heap_base", "__data_end" }, [_]u8{ 2, 1, 3, 3 }, [_]u8{ 0, 0, 1, 2 }) |name, kind, id| {
            try text(a, &b, name);
            try b.appendSlice(a, &.{ kind, id });
        }
        for (c.exports) |x| {
            try text(a, &b, x.name);
            try b.append(a, 0);
            try number(a, &b, first + x.function);
        }
        try section(a, &out, 7, &b);

        if (start) |id| {
            try number(a, &b, first + id);
            try section(a, &out, 8, &b);
        }
        if (c.table.len != 0) {
            try b.appendSlice(a, &.{ 1, 0, 0x41, 1, 0x0b });
            try number(a, &b, c.table.len);
            for (c.table) |id| try number(a, &b, first + id);
            try section(a, &out, 9, &b);
        }

        try number(a, &b, c.bodies.len);
        for (c.bodies) |body| try text(a, &b, body);
        try section(a, &out, 10, &b);

        try c.data(a, &out);
        try c.custom(a, &out);
        try c.named(a, &out);
        // Tools that rewrite the module ask this whether they may use the same.
        try text(a, &b, "target_features");
        try number(a, &b, features.len);
        for (features) |name| {
            try b.append(a, '+');
            try text(a, &b, name);
        }
        try section(a, &out, 0, &b);
        return gpa.dupe(u8, out.items);
    }

    fn data(c: *const CompiledModule, a: A, out: *Bytes) !void {
        const m = c.context.module;
        const rodata = try a.dupe(u8, m.rodata.items);
        const globals = try a.dupe(u8, m.globals.items);
        for (m.vtable_entries.items) |x| std.mem.writeInt(u32, rodata[x.rodata_offset..][0..4], c.context.slot(x.callee) -% (c.context.rodata + x.rodata_offset), .little);
        for (m.data_pointers.items) |p| std.mem.writeInt(u32, globals[p.at..][0..4], switch (p.target) {
            .rodata => |at| c.context.rodata + at,
            .global => |at| c.context.globals + at,
            .function => |id| c.context.slot(id),
            .external => |to| @as(u32, @bitCast(to.distance)) +% (c.context.place(to.sym) orelse return error.UndefinedImport),
        }, .little);
        // A section that a static names is for tools, not for the program.
        for (m.sections.items) |s| @memset((if (s.global) globals else rodata)[s.at..][0..s.len], 0);
        var b: Bytes = .empty;
        var count: u32 = 0;
        for ([_]S{ rodata, globals }, [_]u32{ c.context.rodata, c.context.globals }) |bytes, base| {
            var i: usize = 0;
            while (i < bytes.len) {
                if (bytes[i] == 0) {
                    i += 1;
                    continue;
                }
                const start = i;
                var end = i;
                // Memory starts as zeros. A few of them cost less than another segment.
                while (i < bytes.len and i - end < 32) : (i += 1) if (bytes[i] != 0) {
                    end = i + 1;
                };
                try b.appendSlice(a, &.{ 0, 0x41 });
                try function.signed(a, &b, @as(i32, @bitCast(base + @as(u32, @intCast(start)))));
                try b.append(a, 0x0b);
                try text(a, &b, bytes[start..end]);
                count += 1;
            }
        }
        if (count == 0) return;
        var all: Bytes = .empty;
        try number(a, &all, count);
        try all.appendSlice(a, b.items);
        try section(a, out, 11, &all);
    }

    fn custom(c: *const CompiledModule, a: A, out: *Bytes) !void {
        const m = c.context.module;
        for (m.sections.items) |s| {
            if (s.len == 0) continue;
            for (m.data_pointers.items) |p| if (s.global and p.at >= s.at and p.at < s.at + s.len) return error.PointerInSection;
            var b: Bytes = .empty;
            try text(a, &b, s.name);
            try b.appendSlice(a, (if (s.global) m.globals.items else m.rodata.items)[s.at..][0..s.len]);
            try section(a, out, 0, &b);
        }
    }

    fn named(c: *const CompiledModule, a: A, out: *Bytes) !void {
        const m = c.context.module;
        const first = c.context.imports.len;
        var b: Bytes = .empty;
        try text(a, &b, "name");
        var list: Bytes = .empty;
        try number(a, &list, first + c.bodies.len);
        for (c.context.imports, 0..) |x, i| {
            try number(a, &list, i);
            try text(a, &list, (ssa.Import.parse(m.extern_syms.items[x.symbol]) catch return error.InvalidImport).name);
        }
        for (c.context.functions, 0..) |f, i| {
            try number(a, &list, first + i);
            try text(a, &list, if (i < c.names.len) c.names[i] else if (f.name.len != 0) f.name else "made_by_the_compiler");
        }
        try b.append(a, 1);
        try text(a, &b, list.items);
        list.clearRetainingCapacity();
        try list.appendSlice(a, &.{ 1, 0 });
        try text(a, &list, "__stack_pointer");
        try b.append(a, 7);
        try text(a, &b, list.items);
        try section(a, out, 0, &b);
    }
};

fn number(a: A, b: *Bytes, n: usize) !void {
    try function.unsigned(a, b, n);
}
fn text(a: A, b: *Bytes, s: S) !void {
    try number(a, b, s.len);
    try b.appendSlice(a, s);
}
/// Takes what is in `b`.
fn section(a: A, out: *Bytes, id: u8, b: *Bytes) !void {
    try out.append(a, id);
    try text(a, out, b.items);
    b.clearRetainingCapacity();
}

const Batch = struct {
    context: *const Context,
    arenas: []std.heap.ArenaAllocator,
    bodies: []S,
    failures: []?function.Error,

    fn run(self: *const Batch, i: usize, worker: *work_pool.WorkerCtx) void {
        const arena = &self.arenas[worker.worker_id];
        defer _ = arena.reset(.{ .retain_with_limit = 1 << 20 });
        self.make(i, arena.allocator()) catch |err| {
            self.failures[i] = err;
        };
    }
    fn make(self: *const Batch, i: usize, a: A) function.Error!void {
        if (i < self.context.unused.bit_length and self.context.unused.isSet(i)) {
            // Without locals: `unreachable` and `end`.
            self.bodies[i] = try general.dupe(u8, &.{ 0, 0, 0x0b });
            return;
        }
        var f: function.Function = .{ .a = a, .m = self.context, .f = self.context.functions[i], .helper = i >= self.context.module.functions.items.len };
        self.bodies[i] = try general.dupe(u8, try f.compile());
    }
};

/// The functions of C that one instruction does. The library's own bodies for them on this machine are calls of them.
pub const instructions = std.StaticStringMap(u8).initComptime(.{
    .{ "fabsf", 0x8b }, .{ "ceilf", 0x8d },      .{ "floorf", 0x8e }, .{ "truncf", 0x8f },
    .{ "rintf", 0x90 }, .{ "roundevenf", 0x90 }, .{ "sqrtf", 0x91 },  .{ "copysignf", 0x98 },
    .{ "fabs", 0x99 },  .{ "ceil", 0x9b },       .{ "floor", 0x9c },  .{ "trunc", 0x9d },
    .{ "rint", 0x9e },  .{ "roundeven", 0x9e },  .{ "sqrt", 0x9f },   .{ "copysign", 0xa6 },
});

fn symbolOf(c: *const Context, name: S) error{UndefinedImport}!Symbol {
    const x = ssa.Import.parse(name) catch return error.UndefinedImport;
    if (x.weak) return .{ .place = 0 };
    if (x.library == null) {
        const own = std.StaticStringMap(Symbol).initComptime(.{
            .{ "memcpy", .copy },
            .{ "memmove", .copy },
            .{ "memset", .fill },
            .{ "llvm.wasm.memory.size.i32", .size },
            .{ "llvm.wasm.memory.grow.i32", .grow },
            .{ "memcmp", Symbol{ .helper = .memcmp } },
            .{ "bcmp", Symbol{ .helper = .memcmp } },
            .{ "strlen", Symbol{ .helper = .strlen } },
        });
        if (own.get(x.name)) |s| return s;
        if (instructions.get(x.name)) |code| return .{ .instruction = code };
        const end = c.globals + @as(u32, @intCast(c.module.globals.items.len));
        const threads = c.module.threads;
        const last = if (threads.offsets.len == 0) end else @max(end, c.globals + threads.at + threads.size);
        if (std.mem.eql(u8, x.name, "__data_end")) return .{ .place = last };
        if (std.mem.eql(u8, x.name, "__heap_base")) return .{ .place = std.mem.alignForward(u32, last, 16) };
        // The memory starts with whole pages.
        if (std.mem.eql(u8, x.name, "__heap_end")) return .{ .place = std.mem.alignForward(u32, last, page) };
    }
    return .import;
}

/// The call of an import with the function's own arguments, where the function does nothing else.
fn forward(c: *const Context, f: *const ssa.Function) ?u32 {
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const aux = f.insts.items(.aux);
    const types = f.insts.items(.ty);
    if (ops.len > 64) return null;
    var found: ?u32 = null;
    var end: ?ssa.ValueId = null;
    for (ops, types, 0..) |o, t, i| switch (o) {
        .block, .param, .nop, .jump => {},
        .extern_addr => if (c.symbols[lhs[i]] != .import) return null,
        .reinterpret => if (t != .u32 and t != .u64 and t != .ptr) return null,
        .call_indirect => {
            if (found != null or ops[aux[i]] != .extern_addr) return null;
            found = @intCast(i);
        },
        .ret => {
            if (end != null) return null;
            end = lhs[i];
        },
        else => return null,
    };
    const call = found orelse return null;
    const last = end orelse return null;
    const args = f.physicalArgs(call);
    if (args.len != f.param_count) return null;
    for (args, 0..) |v, i| {
        const at = source(ops, lhs, v);
        if (ops[at] != .param or aux[at] != i or !whole(types[at]) or !whole(types[v])) return null;
    }
    if (last != ssa.NONE and (source(ops, lhs, last) != call or !whole(types[call]))) return null;
    return call;
}
fn source(ops: []const ssa.Op, lhs: []const ssa.ValueId, v: ssa.ValueId) ssa.ValueId {
    var at = v;
    while (ops[at] == .reinterpret) at = lhs[at];
    return at;
}
fn whole(t: ssa.IrType) bool {
    return t == .u32 or t == .u64 or t == .ptr;
}

/// `exports` name functions of `m`, which outlives the result.
pub fn compile(gpa: A, m: *const ssa.Module, exports: []const Export, fault: *Fault) Error!CompiledModule {
    var out: CompiledModule = .{ .context = undefined, .arena = .init(gpa), .exports = exports };
    errdefer out.arena.deinit();
    const a = out.arena.allocator();
    const n = m.functions.items.len;
    var all: std.ArrayList(*const ssa.Function) = .empty;
    for (m.functions.items) |*f| try all.append(a, f);
    var c: Context = .{ .module = m, .functions = &.{}, .symbols = try a.alloc(Symbol, m.extern_syms.items.len), .slots = try a.alloc(u32, n) };
    @memset(c.symbols, .unused);
    @memset(c.slots, 0);
    const alignment = @max(16, m.rodata_alignment);
    c.rodata = std.mem.alignForward(u32, stack, alignment);
    const after = std.mem.alignForward(u64, @as(u64, c.rodata) + m.rodata.items.len, @max(16, m.globals_alignment));
    const size = @max(m.globals.items.len, if (m.threads.offsets.len == 0) 0 else @as(u64, m.threads.at) + m.threads.size);
    if (after + size >= 1 << 31) return error.ImageTooLarge;
    c.globals = @intCast(after);
    out.end = @intCast(after + size);

    var table: std.ArrayList(ssa.FnId) = .empty;
    var imports: std.ArrayList(Import) = .empty;
    const Adds = struct {
        fn slot(to: *Context, list: *std.ArrayList(ssa.FnId), b: A, id: ssa.FnId) !void {
            if (id >= to.slots.len) return error.UnsupportedOp;
            if (to.slots[id] != 0) return;
            try list.append(b, id);
            to.slots[id] = @intCast(list.items.len);
        }
        fn typed(to: *Context, b: A, wanted: S) !u32 {
            const entry = try to.types.getOrPut(b, wanted);
            if (!entry.found_existing) entry.key_ptr.* = try b.dupe(u8, wanted);
            return @intCast(entry.index);
        }
        fn helper(to: *Context, list: *std.ArrayList(*const ssa.Function), b: A, which: Helper) !void {
            // One can need another.
            for (which.needs()) |x| try @This().helper(to, list, b, x);
            if (to.helpers.contains(which)) return;
            const f = try b.create(ssa.Function);
            f.* = helpers.build(b, which) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else error.UnsupportedOp;
            to.helpers.put(which, @intCast(list.items.len));
            try list.append(b, f);
        }
    };
    for (m.vtable_entries.items) |x| try Adds.slot(&c, &table, a, x.callee);
    for (m.data_pointers.items) |p| switch (p.target) {
        .function => |id| try Adds.slot(&c, &table, a, id),
        .external => |to| {
            fault.symbol = m.extern_syms.items[to.sym];
            c.symbols[to.sym] = try symbolOf(&c, m.extern_syms.items[to.sym]);
            if (c.symbols[to.sym] != .place) return error.UndefinedImport;
        },
        .rodata, .global => {},
    };
    var buffer: [96]u8 = undefined;
    for (m.functions.items, 0..) |*f, id| {
        fault.* = .{ .function = @intCast(id) };
        const ops = f.insts.items(.op);
        const types = f.insts.items(.ty);
        const aux = f.insts.items(.aux);
        for (ops, 0..) |o, i| switch (o) {
            .fn_ptr => try Adds.slot(&c, &table, a, aux[i]),
            .umulh => if (types[i] != .u16) try Adds.helper(&c, &all, a, .umulh),
            .syscall => if (aux[i] == ssa.SMULH) try Adds.helper(&c, &all, a, .smulh),
            .memchr => try Adds.helper(&c, &all, a, .memchr),
            .sdiv => {
                const by = f.insts.items(.rhs)[i];
                if (ops[by] != .const_u64 or f.constValueAt(by) == std.math.maxInt(u64)) try Adds.helper(&c, &all, a, .sdiv);
            },
            .extern_addr => {
                const symbol = f.insts.items(.lhs)[i];
                fault.symbol = m.extern_syms.items[symbol];
                if (c.symbols[symbol] == .unused) c.symbols[symbol] = try symbolOf(&c, m.extern_syms.items[symbol]);
                if (c.symbols[symbol] == .helper) try Adds.helper(&c, &all, a, c.symbols[symbol].helper);
                fault.symbol = null;
            },
            .call_indirect => {
                const t = try Adds.typed(&c, a, try called(&buffer, f, i));
                if (ops[aux[i]] != .extern_addr) continue;
                const key: Import = .{ .symbol = f.insts.items(.lhs)[aux[i]], .type = t };
                // The callee stands before the call.
                if (c.symbols[key.symbol] != .import) continue;
                const entry = try c.import_ids.getOrPut(a, key);
                if (entry.found_existing) continue;
                entry.value_ptr.* = @intCast(imports.items.len);
                try imports.append(a, key);
            },
            else => {},
        };
    }
    fault.* = .{};
    c.functions = all.items;
    c.imports = imports.items;
    const forwards = try a.alloc(?u32, n);
    c.unused = try .initEmpty(a, n);
    for (forwards, m.functions.items, 0..) |*to, *f, id| {
        to.* = forward(&c, f);
        if (to.* != null and c.slots[id] == 0) c.unused.set(id);
    }
    for (exports) |x| if (x.function < n) c.unused.unset(x.function);
    c.forwards = forwards;
    // An index counts the imports first.
    var it = c.helpers.iterator();
    while (it.next()) |entry| entry.value.* += @intCast(imports.items.len);
    const types = try a.alloc(u32, all.items.len);
    for (types, all.items, 0..) |*t, f, id| {
        fault.function = @intCast(id);
        t.* = try Adds.typed(&c, a, try spell(&buffer, f.param_types[0..f.param_count], f.ret_type));
    }
    for (exports) |x| if (x.function >= n) return error.InvalidExport;

    const bodies = try a.alloc(S, all.items.len);
    const failures = try a.alloc(?function.Error, all.items.len);
    @memset(bodies, "");
    @memset(failures, null);
    defer for (bodies) |body| general.free(body);
    const lease = work_pool.acquireSharedPool() catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else error.WorkerPoolUnavailable;
    defer lease.release();
    const arenas = try a.alloc(std.heap.ArenaAllocator, lease.pool.threadCount());
    for (arenas) |*arena| arena.* = .init(general);
    defer for (arenas) |*arena| arena.deinit();
    const batch: Batch = .{ .context = &c, .arenas = arenas, .bodies = bodies, .failures = failures };
    lease.pool.parallelFor(all.items.len, &batch, Batch.run);
    for (failures, 0..) |failure, id| if (failure) |err| {
        fault.function = @intCast(id);
        return err;
    };
    const kept = try a.alloc(S, bodies.len);
    for (kept, bodies) |*to, body| to.* = try a.dupe(u8, body);
    fault.* = .{};
    try out.fn_byte_offsets.appendNTimes(a, 0, n);
    out.context = c;
    out.types = types;
    out.bodies = kept;
    out.table = table.items;
    return out;
}
