//! The body of one function. A value is an i64, or a float where the SSA says so. An address or a C int is an i32
//! only where an instruction or a signature wants one. A value with one use is made where it is used, if nothing
//! between can tell, and needs no local.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const order = @import("order.zig");
const module = @import("module.zig");
const A = std.mem.Allocator;
const NONE = ssa.NONE;
const V = ssa.ValueId;
const S = []const u8;
const Bytes = std.ArrayList(u8);

pub const Class = enum(u8) { i32 = 0x7f, i64 = 0x7e, f32 = 0x7d, f64 = 0x7c };
pub const Error = A.Error || error{ UnsupportedOp, UnsupportedControlFlow, TooManyLocals, UndefinedImport };

/// How a value travels between functions.
pub fn passed(t: ssa.IrType) Error!Class {
    return switch (t) {
        .u32 => .i32,
        .f32 => .f32,
        .f64 => .f64,
        .u64, .ptr, .u16, .u8, .i1, .variadic_ptr => .i64,
        else => error.UnsupportedOp,
    };
}

fn class(t: ssa.IrType) Error!Class {
    return switch (t) {
        .f32 => .f32,
        .f64 => .f64,
        .u64, .ptr, .u32, .u16, .u8, .i1, .variadic_ptr => .i64,
        else => error.UnsupportedOp,
    };
}

pub fn unsigned(a: A, b: *Bytes, value: u64) !void {
    var v = value;
    while (v >= 0x80) : (v >>= 7) try b.append(a, @as(u8, @truncate(v)) | 0x80);
    try b.append(a, @intCast(v));
}

pub fn signed(a: A, b: *Bytes, value: i64) !void {
    var v = value;
    while (true) {
        const low: u8 = @intCast(v & 0x7f);
        v >>= 7;
        if ((v == 0 and low & 0x40 == 0) or (v == -1 and low & 0x40 != 0)) return b.append(a, low);
        try b.append(a, low | 0x80);
    }
}

const op = struct {
    const @"unreachable" = 0x00;
    const block = 0x02;
    const loop = 0x03;
    const @"if" = 0x04;
    const end = 0x0b;
    const br = 0x0c;
    const br_if = 0x0d;
    const br_table = 0x0e;
    const @"return" = 0x0f;
    const call = 0x10;
    const call_indirect = 0x11;
    const drop = 0x1a;
    const select = 0x1b;
    const local_get = 0x20;
    const local_set = 0x21;
    const local_tee = 0x22;
    const global_get = 0x23;
    const global_set = 0x24;
    const i32_const = 0x41;
    const i64_const = 0x42;
    const wrap = 0xa7;
    const extend = 0xad;
};

/// How a value comes to the stack: `home` from its local, `again` made anew at each use, `inside` made at its one use.
const Plan = enum(u8) { dead, home, again, inside };

pub const Function = struct {
    a: A,
    m: *const module.Context,
    f: *const ssa.Function,
    helper: bool,
    b: Bytes = .empty,
    ops: []const ssa.Op = &.{},
    types: []const ssa.IrType = &.{},
    lhs: []const u32 = &.{},
    rhs: []const u32 = &.{},
    aux: []const u32 = &.{},
    plan: []Plan = &.{},
    uses: []u32 = &.{},
    local: []u32 = &.{},
    last: []u32 = &.{},
    offset: []u32 = &.{},
    locals: std.ArrayList(Class) = .empty,
    free: [4]std.ArrayList(u32) = @splat(.empty),
    scratch: [6]u32 = @splat(NONE),
    frame: u32 = 0,
    fp: u32 = NONE,
    saved: u32 = NONE,
    /// Where the last `local.set` starts and ends, and of which value.
    set: struct { at: usize = 0, end: usize = std.math.maxInt(usize), value: V = NONE } = .{},
    order: order.Order = undefined,
    scopes: []const order.Scope = &.{},
    open: std.ArrayList(order.Scope) = .empty,
    /// Within `open`, by position: the block that ends there, and the loop that starts there.
    leave: []u32 = &.{},
    repeat: []u32 = &.{},
    extra: u32 = 0,
    label: u32 = NONE,
    alignment: u32 = 16,
    /// The values with a local of their own for the whole function.
    keeps: std.ArrayList(bool) = .empty,

    pub fn compile(c: *Function) Error![]const u8 {
        const f = c.f;
        if (f.machine != null) return error.UnsupportedOp;
        c.ops = f.insts.items(.op);
        c.types = f.insts.items(.ty);
        c.lhs = f.insts.items(.lhs);
        c.rhs = f.insts.items(.rhs);
        c.aux = f.insts.items(.aux);
        for (f.param_types[0..f.param_count]) |t| try c.locals.append(c.a, try passed(t));
        const parameters = c.locals.items.len;
        c.order = try order.arrange(c.a, f);
        c.scopes = try order.scopes(c.a, &c.order);
        try c.prepare();
        try c.enter();
        try c.blocks();
        try c.b.append(c.a, op.@"unreachable");
        try c.b.append(c.a, op.end);
        if (c.locals.items.len > 50000) return error.TooManyLocals;
        var head: Bytes = .empty;
        var runs: u32 = 0;
        var text: Bytes = .empty;
        var i = parameters;
        while (i < c.locals.items.len) {
            const t = c.locals.items[i];
            const start = i;
            while (i < c.locals.items.len and c.locals.items[i] == t) i += 1;
            try unsigned(c.a, &text, i - start);
            try text.append(c.a, @backingInt(t));
            runs += 1;
        }
        try unsigned(c.a, &head, runs);
        try head.appendSlice(c.a, text.items);
        try head.appendSlice(c.a, c.b.items);
        return head.items;
    }

    fn again(c: *const Function, v: V) bool {
        return switch (c.ops[v]) {
            .const_u64, .str_ptr, .fn_ptr, .global_addr, .thread_addr, .stack_alloc, .param => true,
            // Only a call names one, and then the import itself is called.
            .extern_addr => true,
            else => false,
        };
    }

    fn pure(o: ssa.Op) bool {
        return switch (o) {
            .add, .sub, .mul, .udiv, .urem, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .select, .gep, .copy => true,
            .umulh, .adds_c, .subs_b, .sdiv, .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .float_resize, .reinterpret => true,
            else => false,
        };
    }

    fn reads(o: ssa.Op) bool {
        return switch (o) {
            .load8, .load16, .load32, .load64 => true,
            else => false,
        };
    }

    fn effect(o: ssa.Op) bool {
        return switch (o) {
            .store8, .store16, .store32, .store64, .call, .call_indirect, .syscall, .atomic_load, .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_cas, .atomic_fence, .memchr => true,
            else => false,
        };
    }

    /// The values that instruction `i` reads, without those of a phi.
    fn operands(c: *const Function, i: usize, out: *[ssa.MAX_PARAMS + 2]V) []const V {
        var n: usize = 0;
        switch (c.ops[i].operands()) {
            .none => {},
            .lhs => if (c.lhs[i] != NONE) {
                out[0] = c.lhs[i];
                n = 1;
            },
            .pair, .triple => {
                out[0] = c.lhs[i];
                out[1] = c.rhs[i];
                n = 2;
                if (c.ops[i].operands() == .triple) {
                    out[2] = c.aux[i];
                    n = 3;
                }
            },
            .arguments, .indirect => {
                const args = c.f.callArgsOf(i);
                @memcpy(out[0..args.len], args);
                n = args.len;
                if (c.ops[i].operands() == .indirect) {
                    out[n] = c.aux[i];
                    n += 1;
                }
            },
        }
        return out[0..n];
    }

    /// What nobody reads, and what only that reads.
    fn unused(c: *Function) Error![]const bool {
        const n = c.ops.len;
        const gone = try c.a.alloc(bool, n);
        @memset(gone, true);
        var live: std.ArrayList(u32) = .empty;
        for (c.order.nodes) |b| if (b < c.order.blocks) {
            const blk = c.f.blocks.items[b];
            for (c.ops[blk.inst_start..blk.inst_end], blk.inst_start..) |o, i| {
                if (pure(o) or reads(o) or o == .phi or c.again(@intCast(i))) continue;
                gone[i] = false;
                try live.append(c.a, @intCast(i));
            }
        };
        var buffer: [ssa.MAX_PARAMS + 2]V = undefined;
        while (live.pop()) |i| {
            for (c.operands(i, &buffer)) |v| if (gone[v]) {
                gone[v] = false;
                try live.append(c.a, v);
            };
            if (c.ops[i] == .phi) for (c.f.phiArgsOf(i)) |in| if (c.order.position[in.block] != NONE and gone[in.value]) {
                gone[in.value] = false;
                try live.append(c.a, in.value);
            };
        }
        return gone;
    }

    fn prepare(c: *Function) Error!void {
        const n = c.ops.len;
        c.plan = try c.a.alloc(Plan, n);
        c.uses = try c.a.alloc(u32, n);
        c.local = try c.a.alloc(u32, n);
        c.last = try c.a.alloc(u32, n);
        c.offset = try c.a.alloc(u32, n);
        @memset(c.plan, .dead);
        @memset(c.uses, 0);
        @memset(c.local, NONE);
        @memset(c.last, 0);
        @memset(c.offset, 0);
        const user = try c.a.alloc(u32, n);
        const home = try c.a.alloc(u32, n);
        const shared = try c.a.alloc(bool, n);
        const made = try c.a.alloc(u32, n);
        const nested = try c.a.alloc(u8, n);
        const effects = try c.a.alloc(u32, n + 1);
        @memset(user, NONE);
        @memset(shared, false);
        @memset(made, 0);
        @memset(nested, 0);
        effects[0] = 0;
        for (c.ops, 0..) |o, i| effects[i + 1] = effects[i] + @intFromBool(effect(o));
        var buffer: [ssa.MAX_PARAMS + 2]V = undefined;
        for (c.order.nodes) |b| if (b < c.order.blocks) {
            const blk = c.f.blocks.items[b];
            for (blk.inst_start..blk.inst_end) |i| home[i] = b;
        };
        const gone = try c.unused();
        for (c.order.nodes) |b| if (b < c.order.blocks) {
            const blk = c.f.blocks.items[b];
            for (blk.inst_start..blk.inst_end) |i| {
                if (gone[i]) continue;
                for (c.operands(i, &buffer)) |v| {
                    c.uses[v] += 1;
                    user[v] = @intCast(i);
                    if (home[v] != b) shared[v] = true;
                }
                if (c.ops[i] == .phi) for (c.f.phiArgsOf(i)) |in| {
                    if (in.value == i or c.order.position[in.block] == NONE) continue;
                    c.uses[in.value] += 1;
                    user[in.value] = c.f.blocks.items[in.block].inst_end - 1;
                    if (home[in.value] != in.block) shared[in.value] = true;
                };
            }
        };
        // Users come after what they use, except around a loop, which only phis close.
        var k = c.order.nodes.len;
        while (k != 0) {
            k -= 1;
            const b = c.order.nodes[k];
            if (b >= c.order.blocks) continue;
            const blk = c.f.blocks.items[b];
            var i: usize = blk.inst_end;
            while (i > blk.inst_start) {
                i -= 1;
                const o = c.ops[i];
                if (gone[i]) continue;
                made[i] = @intCast(i);
                c.plan[i] = if (c.uses[i] == 0) .dead else if (c.again(@intCast(i))) .again else .home;
                if (c.uses[i] == 1 and !shared[i] and (pure(o) or reads(o)) and o != .adds_c and o != .subs_b and user[i] != NONE) {
                    const root = made[user[i]];
                    if (nested[user[i]] < 40 and (!reads(o) or effects[i] == effects[root])) {
                        c.plan[i] = .inside;
                        made[i] = root;
                        nested[i] = nested[user[i]] + 1;
                    }
                }
                for (c.operands(i, &buffer)) |v| c.last[v] = @max(c.last[v], made[i]);
            }
            // What the edges out carry is read at the end.
            for (order.successors(c.f, b)) |to| {
                if (to == NONE) continue;
                const next = c.f.blocks.items[to];
                for (next.inst_start..next.inst_end) |p| {
                    if (c.ops[p] == .block or c.ops[p] == .nop or c.ops[p] == .param) continue;
                    if (c.ops[p] != .phi) break;
                    for (c.f.phiArgsOf(p)) |in| if (in.block == b) {
                        c.last[in.value] = blk.inst_end - 1;
                    };
                }
            }
        }
        // The last loop ran after the uses inside its own block were known, so deferred operands reach their root.
        for (c.order.nodes) |b| if (b < c.order.blocks) {
            const blk = c.f.blocks.items[b];
            for (blk.inst_start..blk.inst_end) |i| {
                if (c.plan[i] == .inside and c.last[i] < made[i]) c.last[i] = made[i];
                if (c.plan[i] == .home) {
                    if (c.ops[i] == .phi or shared[i]) c.local[i] = try c.fresh(try class(c.types[i]));
                }
                if (c.ops[i] != .stack_alloc or c.plan[i] == .dead) continue;
                const alignment = @max(1, c.rhs[i]);
                if (alignment > 16 and c.saved == NONE) c.saved = try c.fresh(.i32);
                c.alignment = @max(c.alignment, alignment);
                c.frame = std.mem.alignForward(u32, c.frame, alignment);
                c.offset[i] = c.frame;
                c.frame += c.lhs[i];
            }
        };
        c.frame = std.mem.alignForward(u32, c.frame, c.alignment);
        if (c.frame != 0) c.fp = try c.fresh(.i32);
    }

    fn fresh(c: *Function, t: Class) !u32 {
        try c.locals.append(c.a, t);
        return @intCast(c.locals.items.len - 1);
    }

    fn temporary(c: *Function, n: usize, t: Class) !u32 {
        if (c.scratch[n] == NONE) c.scratch[n] = try c.fresh(t);
        std.debug.assert(c.locals.items[c.scratch[n]] == t);
        return c.scratch[n];
    }

    fn byte(c: *Function, x: u8) !void {
        try c.b.append(c.a, x);
    }
    fn with(c: *Function, x: u8, n: u64) !void {
        try c.byte(x);
        try unsigned(c.a, &c.b, n);
    }
    fn narrow(c: *Function, k: u32) !void {
        try c.byte(op.i32_const);
        try signed(c.a, &c.b, @as(i32, @bitCast(k)));
    }
    fn wide(c: *Function, k: u64) !void {
        try c.byte(op.i64_const);
        try signed(c.a, &c.b, @bitCast(k));
    }

    fn enter(c: *Function) !void {
        if (c.frame == 0) return;
        try c.with(op.global_get, 0);
        if (c.saved != NONE) try c.with(op.local_tee, c.saved);
        try c.narrow(c.frame);
        try c.byte(0x6b);
        if (c.saved != NONE) {
            try c.narrow(0 -% c.alignment);
            try c.byte(0x71);
        }
        try c.with(op.local_tee, c.fp);
        try c.with(op.global_set, 0);
    }

    fn exit(c: *Function) !void {
        if (c.frame != 0) {
            if (c.saved != NONE) try c.with(op.local_get, c.saved) else {
                try c.with(op.local_get, c.fp);
                try c.narrow(c.frame);
                try c.byte(0x6a);
            }
            try c.with(op.global_set, 0);
        }
        try c.byte(op.@"return");
    }

    /// From the local of `v`. One that was just set never leaves the stack.
    fn get(c: *Function, v: V) !void {
        if (c.set.end == c.b.items.len and c.set.value == v) {
            if (c.uses[v] == 1 and c.ops[v] != .phi) {
                c.b.items.len = c.set.at;
            } else c.b.items[c.set.at] = op.local_tee;
            c.set.end = std.math.maxInt(usize);
            return;
        }
        std.debug.assert(c.local[v] != NONE);
        try c.with(op.local_get, c.local[v]);
    }

    fn constant(c: *const Function, v: V) ?u64 {
        return if (c.ops[v] == .const_u64) c.f.constValueAt(v) else null;
    }

    fn address(c: *const Function, v: V) Error!?u32 {
        return switch (c.ops[v]) {
            .str_ptr => c.m.rodata + c.lhs[v],
            .global_addr => c.m.globals + c.lhs[v],
            .thread_addr => c.m.globals + c.m.module.threads.at + (c.m.module.threads.offset(c.lhs[v]) catch return error.UnsupportedOp),
            .fn_ptr => c.m.slot(c.aux[v]),
            .extern_addr => c.m.place(c.lhs[v]) orelse return error.UndefinedImport,
            else => null,
        };
    }

    fn value(c: *Function, v: V, want: Class) Error!void {
        const have = try class(c.types[v]);
        if (have == want) return if (want == .i64) c.full(v) else c.float(v);
        switch (want) {
            .i32 => switch (have) {
                .i64 => try c.low(v),
                .f32 => {
                    try c.float(v);
                    try c.byte(0xbc);
                },
                else => {
                    try c.float(v);
                    try c.b.appendSlice(c.a, &.{ 0xbd, op.wrap });
                },
            },
            .i64 => {
                try c.float(v);
                try c.b.appendSlice(c.a, if (have == .f32) &.{ 0xbc, op.extend } else &.{0xbd});
            },
            .f32 => {
                try c.value(v, .i32);
                try c.byte(0xbe);
            },
            .f64 => {
                try c.value(v, .i64);
                try c.byte(0xbf);
            },
        }
    }

    /// Whether the upper half of `v` is zero.
    fn small(c: *const Function, v: V) bool {
        return switch (c.ops[v]) {
            .const_u64 => c.f.constValueAt(v) <= std.math.maxInt(u32),
            .load8, .load16, .load32, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .adds_c, .subs_b => true,
            .str_ptr, .fn_ptr, .global_addr, .thread_addr, .stack_alloc => true,
            .param => c.types[v] == .u32 or c.types[v] == .u16,
            .bit_and => blk: {
                for ([_]V{ c.lhs[v], c.rhs[v] }) |x| if (c.constant(x)) |k| if (k <= std.math.maxInt(u32)) break :blk true;
                break :blk c.types[v] == .u16;
            },
            .lsr => if (c.constant(c.rhs[v])) |k| k & 63 >= 32 else false,
            else => false,
        };
    }

    fn compares(o: ssa.Op) bool {
        return switch (o) {
            .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => true,
            else => false,
        };
    }

    /// An i32 that is zero or one.
    fn compare(c: *Function, v: V) Error!void {
        const x = c.lhs[v];
        const y = c.rhs[v];
        const o = c.ops[v];
        switch (o) {
            .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => {
                const t: Class = if (c.types[x] == .f32) .f32 else .f64;
                try c.value(x, t);
                try c.value(y, t);
                const n: u8 = switch (o) {
                    .fcmp_eq => 0,
                    .fcmp_ne => 1,
                    .fcmp_lt => 2,
                    else => 4,
                };
                return c.byte((if (t == .f32) @as(u8, 0x5b) else 0x61) + n);
            },
            else => {},
        }
        const orders = o == .cmp_lt or o == .cmp_le;
        const half = c.small(x) and c.small(y) and !orders;
        if ((o == .cmp_eq or o == .cmp_ne) and c.constant(y) == 0) {
            if (half) try c.low(x) else try c.full(x);
            if (o == .cmp_ne) {
                if (half) try c.narrow(0) else try c.wide(0);
                return c.byte(if (half) 0x47 else 0x52);
            }
            return c.byte(if (half) 0x45 else 0x50);
        }
        for ([_]V{ x, y }) |z| {
            if (half) try c.low(z) else try c.full(z);
            if (orders and c.types[x] == .u16) try c.byte(0xc3);
        }
        const n: u8 = switch (o) {
            .cmp_eq => 0,
            .cmp_ne => 1,
            .cmp_lt => 2,
            .cmp_ult => 3,
            .cmp_le => 6,
            else => 7,
        };
        try c.byte((if (half) @as(u8, 0x46) else 0x51) + n);
    }

    /// An i32 that is zero exactly if `v` is.
    fn truth(c: *Function, v: V) Error!void {
        if (c.plan[v] != .home and compares(c.ops[v])) return c.compare(v);
        if (c.small(v) or c.types[v] == .i1) return c.low(v);
        try c.full(v);
        try c.wide(0);
        try c.byte(0x52);
    }

    /// The lower half of an integer.
    fn low(c: *Function, v: V) Error!void {
        if (c.plan[v] == .home) {
            try c.get(v);
            return c.byte(op.wrap);
        }
        if (try c.address(v)) |at| return c.narrow(at);
        const x = c.lhs[v];
        const y = c.rhs[v];
        const o = c.ops[v];
        if (compares(o)) return c.compare(v);
        switch (o) {
            .const_u64 => return c.narrow(@truncate(c.f.constValueAt(v))),
            .stack_alloc => {
                if (c.fp == NONE) return c.narrow(@max(1, c.rhs[v]));
                try c.with(op.local_get, c.fp);
                if (c.offset[v] == 0) return;
                try c.narrow(c.offset[v]);
                return c.byte(0x6a);
            },
            .param => if (c.types[v] == .u32) return c.with(op.local_get, c.aux[v]),
            .add, .sub, .mul, .bit_and, .bit_or, .bit_xor => {
                try c.low(x);
                try c.low(y);
                try c.byte(switch (o) {
                    .add => 0x6a,
                    .sub => 0x6b,
                    .mul => 0x6c,
                    .bit_and => 0x71,
                    .bit_or => 0x72,
                    else => 0x73,
                });
                if (c.types[v] == .u16) {
                    try c.narrow(0xffff);
                    try c.byte(0x71);
                }
                return;
            },
            .gep => {
                try c.low(x);
                try c.low(y);
                if (c.aux[v] != 1) {
                    try c.narrow(c.aux[v]);
                    try c.byte(0x6c);
                }
                return c.byte(0x6a);
            },
            .shl => if (c.types[v] != .u16) if (c.constant(y)) |k| if (k & 63 < 32) {
                try c.low(x);
                try c.narrow(@intCast(k & 63));
                return c.byte(0x74);
            },
            .select => {
                try c.low(y);
                try c.low(c.aux[v]);
                try c.truth(x);
                return c.byte(op.select);
            },
            .copy, .reinterpret => if (c.types[v] != .u16 or c.types[x] == .u16) return c.value(x, .i32),
            .load8, .load16, .load32, .load64 => {
                try c.low(x);
                return c.memory(switch (o) {
                    .load8 => 0x2d,
                    .load16 => 0x2f,
                    else => 0x28,
                }, y);
            },
            else => {},
        }
        try c.full(v);
        try c.byte(op.wrap);
    }

    fn memory(c: *Function, code: u8, offset: u32) !void {
        try c.byte(code);
        const alignment: u8 = switch (code) {
            0x2c, 0x2d, 0x30, 0x31, 0x3a, 0x3c => 0,
            0x2e, 0x2f, 0x32, 0x33, 0x3b, 0x3d => 1,
            0x28, 0x2a, 0x34, 0x35, 0x36, 0x38, 0x3e => 2,
            else => 3,
        };
        try c.byte(alignment);
        try unsigned(c.a, &c.b, offset);
    }

    fn full(c: *Function, v: V) Error!void {
        if (c.plan[v] == .home) return c.get(v);
        try c.make(v);
    }

    fn float(c: *Function, v: V) Error!void {
        if (c.plan[v] == .home) return c.get(v);
        try c.make(v);
    }

    /// Computes `v` in its own class.
    fn make(c: *Function, v: V) Error!void {
        const o = c.ops[v];
        const x = c.lhs[v];
        const y = c.rhs[v];
        const t = c.types[v];
        const own = try class(t);
        if (try c.address(v)) |at| return c.wide(at);
        if (compares(o)) {
            try c.compare(v);
            return c.byte(op.extend);
        }
        switch (o) {
            .const_u64 => {
                const k = c.f.constValueAt(v);
                switch (own) {
                    .f32 => {
                        try c.byte(0x43);
                        try c.b.appendSlice(c.a, std.mem.asBytes(&std.mem.nativeToLittle(u32, @truncate(k))));
                    },
                    .f64 => {
                        try c.byte(0x44);
                        try c.b.appendSlice(c.a, std.mem.asBytes(&std.mem.nativeToLittle(u64, k)));
                    },
                    else => try c.wide(k),
                }
            },
            .stack_alloc => {
                try c.low(v);
                try c.byte(op.extend);
            },
            .param => {
                try c.with(op.local_get, c.aux[v]);
                if (t == .u32) try c.byte(op.extend);
                if (t == .u16) {
                    try c.wide(0xffff);
                    try c.byte(0x83);
                }
            },
            .copy, .reinterpret => {
                try c.value(x, own);
                if (t == .u16 and c.types[x] != .u16) {
                    try c.wide(0xffff);
                    try c.byte(0x83);
                }
            },
            .add, .sub, .mul, .udiv, .sdiv, .urem, .bit_and, .bit_or, .bit_xor, .lsr, .shl, .asr => {
                if (t == .u16 or c.types[x] == .u16) return c.word(v);
                const k = c.constant(y);
                if (o == .sdiv and !c.helper and (k == null or k == std.math.maxInt(u64))) return c.help(.sdiv, &.{ x, y });
                if (o == .bit_and and k != null and k.? <= std.math.maxInt(u32) and k.? != std.math.maxInt(u32) and c.plan[x] != .home) {
                    try c.low(x);
                    try c.narrow(@intCast(k.?));
                    return c.b.appendSlice(c.a, &.{ 0x71, op.extend });
                }
                try c.full(x);
                try c.full(y);
                try c.byte(arithmetic(o));
            },
            .umulh => {
                if (t != .u16) return c.help(.umulh, &.{ x, y });
                try c.full(x);
                try c.full(y);
                try c.byte(0x7e);
                try c.wide(16);
                try c.byte(0x88);
                try c.wide(0xffff);
                try c.byte(0x83);
            },
            .gep => {
                try c.full(x);
                try c.full(y);
                if (c.aux[v] != 1) {
                    try c.wide(c.aux[v]);
                    try c.byte(0x7e);
                }
                try c.byte(0x7c);
            },
            .select => {
                try c.value(y, own);
                try c.value(c.aux[v], own);
                try c.truth(x);
                try c.byte(op.select);
            },
            .adds_c, .subs_b => try c.carry(v),
            .load8, .load16, .load32, .load64 => {
                try c.low(x);
                switch (own) {
                    .f32 => try c.memory(0x2a, y),
                    .f64 => try c.memory(0x2b, y),
                    else => switch (o) {
                        .load8 => {
                            try c.memory(0x2d, y);
                            try c.byte(op.extend);
                        },
                        .load16 => {
                            try c.memory(0x2f, y);
                            try c.byte(op.extend);
                        },
                        .load32 => try c.memory(0x35, y),
                        else => try c.memory(0x29, y),
                    },
                }
            },
            .fadd, .fsub, .fmul, .fdiv => {
                const single = t == .f32;
                const as: Class = if (single) .f32 else .f64;
                try c.value(x, as);
                try c.value(y, as);
                try c.byte(@as(u8, if (single) 0x92 else 0xa0) + @as(u8, switch (o) {
                    .fadd => 0,
                    .fsub => 1,
                    .fmul => 2,
                    else => 3,
                }));
                if (own == .i64) try c.byte(0xbd);
            },
            .fneg, .fsqrt => {
                const single = t == .f32;
                try c.value(x, if (single) .f32 else .f64);
                try c.byte(if (o == .fneg) (if (single) 0x8c else 0x9a) else if (single) 0x91 else 0x9f);
                if (own == .i64) try c.byte(0xbd);
            },
            .u64_to_f64, .i64_to_f64 => {
                try c.value(x, .i64);
                try c.byte(if (t == .f32) (if (o == .u64_to_f64) 0xb5 else 0xb4) else if (o == .u64_to_f64) 0xba else 0xb9);
                if (own == .i64) try c.byte(0xbd);
            },
            .f64_to_u64, .f64_to_i64 => {
                const single = c.types[x] == .f32;
                try c.value(x, if (single) .f32 else .f64);
                try c.b.appendSlice(c.a, &.{ 0xfc, @as(u8, if (single) 4 else 6) + @intFromBool(o == .f64_to_u64) });
            },
            .float_resize => {
                if (!t.isFloat() or !c.types[x].isFloat()) return error.UnsupportedOp;
                try c.float(x);
                if (t != c.types[x]) try c.byte(if (t == .f32) 0xb6 else 0xbb);
            },
            else => return error.UnsupportedOp,
        }
    }

    fn arithmetic(o: ssa.Op) u8 {
        return switch (o) {
            .add => 0x7c,
            .sub => 0x7d,
            .mul => 0x7e,
            .sdiv => 0x7f,
            .udiv => 0x80,
            .urem => 0x82,
            .bit_and => 0x83,
            .bit_or => 0x84,
            .bit_xor => 0x85,
            .shl => 0x86,
            .asr => 0x87,
            .lsr => 0x88,
            else => unreachable,
        };
    }

    /// Sixteen bits, whose sign the wide instructions do not see.
    fn word(c: *Function, v: V) Error!void {
        const o = c.ops[v];
        const x = c.lhs[v];
        const y = c.rhs[v];
        const shifts = o == .shl or o == .lsr or o == .asr;
        const signs = (o == .asr or o == .sdiv) and c.types[x] == .u16;
        try c.full(x);
        if (signs) try c.byte(0xc3);
        try c.full(y);
        if (signs and o == .sdiv) try c.byte(0xc3);
        if (shifts and c.types[v] == .u16) {
            try c.wide(15);
            try c.byte(0x83);
        }
        try c.byte(arithmetic(o));
        if (c.types[v] != .u16) return;
        try c.wide(0xffff);
        try c.byte(0x83);
    }

    fn carry(c: *Function, v: V) Error!void {
        const adds = c.ops[v] == .adds_c;
        const x = c.lhs[v];
        const y = c.rhs[v];
        const half = c.types[x] == .u16;
        if (!adds) {
            for ([_]V{ x, y }) |z| {
                try c.full(z);
                if (half) {
                    try c.wide(0xffff);
                    try c.byte(0x83);
                }
            }
            return c.b.appendSlice(c.a, &.{ 0x54, op.extend });
        }
        if (half) {
            try c.full(x);
            try c.full(y);
            try c.byte(0x7c);
            try c.wide(16);
            try c.byte(0x88);
            try c.wide(1);
            return c.byte(0x83);
        }
        // The sum is below an operand exactly if it wrapped. No operand holds another carry, which has a local.
        const t = try c.temporary(1, .i64);
        try c.full(x);
        try c.with(op.local_tee, t);
        try c.full(y);
        try c.byte(0x7c);
        try c.with(op.local_get, t);
        try c.b.appendSlice(c.a, &.{ 0x54, op.extend });
    }

    fn help(c: *Function, which: module.Helper, args: []const V) Error!void {
        for (args) |v| try c.value(v, .i64);
        try c.with(op.call, c.m.helpers.get(which) orelse return error.UnsupportedOp);
    }

    fn blocks(c: *Function) Error!void {
        const n = c.order.nodes.len;
        c.leave = try c.a.alloc(u32, n + 1);
        c.repeat = try c.a.alloc(u32, n + 1);
        const expires = try c.a.alloc(u32, c.ops.len);
        const chain = try c.a.alloc(u32, c.ops.len);
        @memset(expires, NONE);
        if (c.order.labels != 0) c.label = try c.fresh(.i32);
        var next: usize = 0;
        for (c.order.nodes, 0..) |node, p| {
            while (c.open.items.len != 0 and c.open.items[c.open.items.len - 1].end == p) {
                _ = c.open.pop();
                try c.byte(op.end);
            }
            while (next < c.scopes.len and c.scopes[next].start == p) : (next += 1) {
                const s = c.scopes[next];
                if (s.loop) c.repeat[p] = @intCast(c.open.items.len) else c.leave[s.end] = @intCast(c.open.items.len);
                try c.open.append(c.a, s);
                try c.b.appendSlice(c.a, &.{ if (s.loop) op.loop else op.block, 0x40 });
            }
            if (node >= c.order.blocks) {
                try c.choose(node);
                continue;
            }
            const blk = c.f.blocks.items[node];
            for (blk.inst_start..blk.inst_end) |i| {
                try c.instruction(@intCast(i), node);
                // What was read for the last time gives its local to the next.
                var v = expires[i];
                while (v != NONE) : (v = chain[v]) try c.free[@backingInt(c.locals.items[c.local[v]]) - 0x7c].append(c.a, c.local[v]);
                if (c.plan[i] != .home or c.taken(i)) continue;
                const to = c.last[i];
                if (to >= blk.inst_end or to <= i) continue;
                chain[i] = expires[to];
                expires[to] = @intCast(i);
            }
        }
        while (c.open.pop()) |_| try c.byte(op.end);
    }

    /// Whether the local of `i` is its own for the whole function.
    fn taken(c: *const Function, i: usize) bool {
        return c.ops[i] == .phi or c.keeps.items.len > i and c.keeps.items[i];
    }

    fn depth(c: *const Function, p: u32, target: u32) u32 {
        const at = if (target <= p) c.repeat[target] else c.leave[target];
        return @as(u32, @intCast(c.open.items.len)) - 1 - at + c.extra;
    }

    fn choose(c: *Function, node: u32) Error!void {
        const p = c.order.position[node];
        const cases = c.order.dispatches[node - c.order.blocks].cases;
        try c.with(op.local_get, c.label);
        try c.with(op.br_table, c.order.labels);
        for (0..c.order.labels) |k| {
            var to = cases[0].next;
            for (cases) |x| if (c.order.label[x.block] == k) {
                to = x.next;
            };
            try unsigned(c.a, &c.b, c.depth(p, c.order.position[to]));
        }
        try unsigned(c.a, &c.b, c.depth(p, c.order.position[cases[0].next]));
    }

    /// What an edge has to do before it is taken: its phis, and the label for a dispatch.
    fn moves(c: *Function, from: u32, e: usize, write: bool) Error!bool {
        const to = order.successors(c.f, from)[e];
        const blk = c.f.blocks.items[to];
        var list: std.ArrayList(V) = .empty;
        for (blk.inst_start..blk.inst_end) |i| {
            if (c.ops[i] == .block or c.ops[i] == .nop or c.ops[i] == .param) continue;
            if (c.ops[i] != .phi) break;
            if (c.plan[i] != .home) continue;
            for (c.f.phiArgsOf(i)) |in| {
                if (in.block != from) continue;
                if (in.value == i) break;
                if (!write) return true;
                try c.value(in.value, try class(c.types[i]));
                try list.append(c.a, @intCast(i));
                break;
            }
        }
        while (list.pop()) |v| try c.with(op.local_set, c.local[v]);
        if (c.order.next[from][e] == to) return list.capacity != 0;
        if (!write) return true;
        try c.narrow(c.order.label[to]);
        try c.with(op.local_set, c.label);
        return true;
    }

    fn edge(c: *Function, from: u32, e: usize, falls: bool) Error!void {
        _ = try c.moves(from, e, true);
        if (falls) return;
        try c.with(op.br, c.depth(c.order.position[from], c.order.position[c.order.next[from][e]]));
    }

    fn branch(c: *Function, i: u32, b: u32) Error!void {
        const through = order.falls(&c.order, b);
        const v = c.lhs[i];
        if (through == 0) {
            if (!c.small(v) and c.types[v] != .i1 and !(c.plan[v] != .home and compares(c.ops[v]))) {
                try c.full(v);
                try c.byte(0x50);
            } else {
                try c.truth(v);
                try c.byte(0x45);
            }
        } else try c.truth(v);
        const away: usize = if (through == 0) 1 else 0;
        if (try c.moves(b, away, false)) {
            try c.b.appendSlice(c.a, &.{ op.@"if", 0x40 });
            c.extra += 1;
            try c.edge(b, away, false);
            c.extra -= 1;
            try c.byte(op.end);
        } else try c.with(op.br_if, c.depth(c.order.position[b], c.order.position[c.order.next[b][away]]));
        try c.edge(b, 1 - away, through != null);
    }

    /// Takes the result of an effect from the stack.
    fn result(c: *Function, i: V) Error!void {
        if (c.plan[i] == .dead) return c.byte(op.drop);
        try c.keep(i);
    }

    fn keep(c: *Function, i: V) Error!void {
        if (c.local[i] == NONE) {
            const t = try class(c.types[i]);
            const list = &c.free[@backingInt(t) - 0x7c];
            c.local[i] = list.pop() orelse try c.fresh(t);
        } else {
            if (c.keeps.items.len == 0) try c.keeps.appendNTimes(c.a, false, c.ops.len);
            c.keeps.items[i] = true;
        }
        const at = c.b.items.len;
        try c.with(op.local_set, c.local[i]);
        c.set = .{ .at = at, .end = c.b.items.len, .value = i };
    }

    fn instruction(c: *Function, i: u32, b: u32) Error!void {
        const o = c.ops[i];
        const x = c.lhs[i];
        const y = c.rhs[i];
        if (pure(o) or reads(o)) {
            if (c.plan[i] != .home) return;
            try c.make(i);
            return c.keep(i);
        }
        switch (o) {
            .block, .param, .nop, .phi, .const_u64, .str_ptr, .fn_ptr, .global_addr, .thread_addr, .extern_addr, .stack_alloc => {},
            .jump => try c.edge(b, 1, order.falls(&c.order, b) != null),
            .unwind => try c.edge(b, 1, order.falls(&c.order, b) != null),
            .branch => try c.branch(i, b),
            .trap => try c.byte(op.@"unreachable"),
            .ret => {
                const t = c.f.ret_type;
                if (t == .pair64) {
                    for ([_]u32{ 0, 8 }) |at| {
                        try c.low(x);
                        try c.memory(0x29, at);
                    }
                } else if (t != .void) {
                    if (x == NONE) return error.UnsupportedOp;
                    try c.value(x, try passed(t));
                }
                try c.exit();
            },
            .store8, .store16, .store32, .store64 => {
                try c.low(x);
                const t = c.types[y];
                if (o == .store32 and t == .f32) {
                    try c.float(y);
                    return c.memory(0x38, c.aux[i]);
                }
                if (o == .store64 and t == .f64) {
                    try c.float(y);
                    return c.memory(0x39, c.aux[i]);
                }
                try c.value(y, if (o == .store64) .i64 else .i32);
                try c.memory(switch (o) {
                    .store8 => 0x3a,
                    .store16 => 0x3b,
                    .store32 => 0x36,
                    else => 0x37,
                }, c.aux[i]);
            },
            .atomic_fence => switch ((ssa.Barrier.decode(c.aux[i]) orelse return error.UnsupportedOp).kind) {
                .full, .compiler => {},
                .breakpoint => try c.byte(op.@"unreachable"),
                else => return error.UnsupportedOp,
            },
            .atomic_load, .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_cas => try c.atomic(i),
            .memchr => {
                try c.help(.memchr, &.{ x, y, c.aux[i] });
                try c.result(i);
            },
            .syscall => try c.vector(i),
            .call, .call_indirect => try c.call(i),
            else => return error.UnsupportedOp,
        }
    }

    /// One thread runs, so plain accesses are atomic.
    fn atomic(c: *Function, i: u32) Error!void {
        const codes: [2]u8 = switch (c.types[i]) {
            .u8 => .{ 0x31, 0x3c },
            .u16 => .{ 0x33, 0x3d },
            .u32 => .{ 0x35, 0x3e },
            .u64, .ptr => .{ 0x29, 0x37 },
            else => return error.UnsupportedOp,
        };
        const o = c.ops[i];
        const y = c.rhs[i];
        try c.low(c.lhs[i]);
        if (o == .atomic_load) {
            try c.memory(codes[0], 0);
            return c.result(i);
        }
        if (o == .atomic_store) {
            try c.value(y, .i64);
            return c.memory(codes[1], 0);
        }
        const at = try c.temporary(0, .i32);
        const old = try c.temporary(3, .i64);
        try c.with(op.local_tee, at);
        try c.memory(codes[0], 0);
        try c.with(op.local_set, old);
        if (o == .atomic_cas) {
            const input = try c.temporary(4, .i64);
            try c.value(y, .i64);
            switch (c.types[i]) {
                .u8 => try c.wide(0xff),
                .u16 => try c.wide(0xffff),
                .u32 => try c.wide(0xffffffff),
                else => {},
            }
            if (c.types[i].byteWidth() != 8) try c.byte(0x83);
            try c.with(op.local_set, input);
            try c.with(op.local_get, at);
            try c.value(c.aux[i], .i64);
            try c.with(op.local_get, old);
            try c.with(op.local_get, old);
            try c.with(op.local_get, input);
            try c.b.appendSlice(c.a, &.{ 0x51, op.select });
        } else {
            try c.with(op.local_get, at);
            if (o != .atomic_rmw_xchg) try c.with(op.local_get, old);
            try c.value(y, .i64);
            switch (o) {
                .atomic_rmw_add => try c.byte(0x7c),
                .atomic_rmw_sub => try c.byte(0x7d),
                .atomic_rmw_and => try c.byte(0x83),
                .atomic_rmw_or => try c.byte(0x84),
                .atomic_rmw_xor => try c.byte(0x85),
                else => {},
            }
        }
        try c.memory(codes[1], 0);
        if (c.plan[i] == .dead) return;
        try c.with(op.local_get, old);
        try c.keep(i);
    }

    fn vector(c: *Function, i: u32) Error!void {
        const args = c.f.callArgsOf(i);
        if (c.aux[i] == ssa.SMULH) {
            try c.help(.smulh, args);
            return c.result(i);
        }
        const which = ssa.VectorOp.decode(c.aux[i]) orelse return error.UnsupportedOp;
        const from = try c.temporary(0, .i32);
        const to = try c.temporary(5, .i32);
        switch (which) {
            .vload128, .vstore128 => {
                try c.low(args[0]);
                try c.with(op.local_set, from);
                try c.low(args[1]);
                try c.with(op.local_set, to);
                const first = try c.temporary(3, .i64);
                try c.with(op.local_get, from);
                try c.memory(0x29, 0);
                try c.with(op.local_set, first);
                try c.with(op.local_get, to);
                try c.with(op.local_get, from);
                try c.memory(0x29, 8);
                try c.memory(0x37, 8);
                try c.with(op.local_get, to);
                try c.with(op.local_get, first);
                try c.memory(0x37, 0);
            },
            .vsplat64 => {
                try c.low(args[1]);
                try c.with(op.local_set, to);
                const v = try c.temporary(3, .i64);
                try c.value(args[0], .i64);
                try c.with(op.local_set, v);
                for ([_]u32{ 0, 8 }) |at| {
                    try c.with(op.local_get, to);
                    try c.with(op.local_get, v);
                    try c.memory(0x37, at);
                }
            },
            else => return error.UnsupportedOp,
        }
    }

    fn call(c: *Function, i: u32) Error!void {
        const all = c.f.callArgsOf(i);
        const t = c.types[i];
        const pair = t.isPair();
        if (pair and t != .pair64) return error.UnsupportedOp;
        const args = all[@intFromBool(pair)..];
        if (c.ops[i] == .call) {
            const callee = c.aux[i];
            const f = c.m.functions[callee];
            if (args.len != f.param_count) return error.UnsupportedOp;
            if (callee < c.m.forwards.len) if (c.m.forwards[callee]) |inner| {
                const symbol = f.insts.items(.lhs)[f.insts.items(.aux)[inner]];
                const types = f.insts.items(.ty);
                for (args, f.physicalArgs(inner)) |v, p| try c.value(v, try passed(types[p]));
                try c.with(op.call, c.m.import(symbol, try c.m.typeOf(f, inner)) orelse return error.UndefinedImport);
                return c.take(i, types[inner], all);
            };
            for (args, f.param_types[0..args.len]) |v, p| try c.value(v, try passed(p));
            try c.with(op.call, c.m.imports.len + callee);
            return c.take(i, f.ret_type, all);
        }
        const target = c.aux[i];
        if (c.ops[target] == .extern_addr) {
            switch (c.m.symbols[c.lhs[target]]) {
                .copy, .fill => {
                    if (args.len != 3) return error.UnsupportedOp;
                    const to = try c.temporary(0, .i32);
                    try c.value(args[0], .i32);
                    if (c.plan[i] != .dead) try c.with(op.local_tee, to);
                    try c.value(args[1], .i32);
                    try c.value(args[2], .i32);
                    try c.b.appendSlice(c.a, if (c.m.symbols[c.lhs[target]] == .copy) &.{ 0xfc, 0x0a, 0, 0 } else &.{ 0xfc, 0x0b, 0 });
                    if (c.plan[i] == .dead) return;
                    try c.with(op.local_get, to);
                    try c.byte(op.extend);
                    return c.keep(i);
                },
                // Both name the memory first.
                .size, .grow => {
                    const grow = c.m.symbols[c.lhs[target]] == .grow;
                    if (args.len != @as(usize, if (grow) 2 else 1)) return error.UnsupportedOp;
                    if (grow) try c.value(args[1], .i32);
                    try c.b.appendSlice(c.a, &.{ if (grow) 0x40 else 0x3f, 0 });
                    return c.take(i, .u32, all);
                },
                .instruction => |code| {
                    for (args) |v| try c.value(v, try passed(c.types[v]));
                    try c.byte(code);
                },
                .helper => |which| {
                    try c.help(which, args);
                    return if (t == .void) c.byte(op.drop) else c.result(i);
                },
                .import => {
                    for (args) |v| try c.value(v, try passed(c.types[v]));
                    try c.with(op.call, c.m.import(c.lhs[target], try c.m.typeOf(c.f, i)) orelse return error.UndefinedImport);
                },
                .place, .unused => return error.UndefinedImport,
            }
            return c.take(i, t, all);
        }
        for (args) |v| try c.value(v, try passed(c.types[v]));
        try c.low(target);
        try c.with(op.call_indirect, try c.m.typeOf(c.f, i));
        try c.byte(0);
        try c.take(i, t, all);
    }

    /// The result of a call whose callee returns `t`.
    fn take(c: *Function, i: u32, t: ssa.IrType, all: []const V) Error!void {
        const want = c.types[i];
        if (t == .pair64) {
            if (want != .pair64) return error.UnsupportedOp;
            const lo = try c.temporary(3, .i64);
            const hi = try c.temporary(4, .i64);
            try c.with(op.local_set, hi);
            try c.with(op.local_set, lo);
            for ([_]u32{ lo, hi }, [_]u32{ 0, 8 }) |from, at| {
                try c.low(all[0]);
                try c.with(op.local_get, from);
                try c.memory(0x37, at);
            }
            return;
        }
        if (t == .void) {
            if (want == .void or c.plan[i] == .dead) return;
            // Nothing gets here.
            try c.byte(op.@"unreachable");
            return c.keep(i);
        }
        if (want == .void or c.plan[i] == .dead) return c.byte(op.drop);
        if (t == .u32) try c.byte(op.extend);
        if (try class(t) != try class(want)) return error.UnsupportedOp;
        try c.keep(i);
    }
};
