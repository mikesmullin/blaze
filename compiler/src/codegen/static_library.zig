//! The members of static libraries that a program needs, placed so that an image can hold them. A member comes in when
//! something names a symbol that it defines, as with every linker, and then it comes in whole.
const std = @import("std");
const A = std.mem.Allocator;
const S = []const u8;

/// Where the bytes of a member go. Each part is one range of the image.
pub const Part = enum { code, rodata, data, bss };
pub const Parts = std.EnumArray(Part, struct { len: u64 = 0, alignment: u64 = 1 });
/// Final addresses, and where each part starts in the file. The fourth part has no bytes there.
pub const Places = struct {
    parts: std.EnumArray(Part, struct { address: u64 = 0, at: usize = 0 }) = .initFill(.{}),
    got: struct { address: u64 = 0, at: usize = 0 } = .{},
    /// What a linker defines itself.
    own: []const struct { S, u64 } = &.{},
};

const Section = struct { part: ?Part = null, at: u64 = 0, offset: usize = 0, len: usize = 0 };
const Object = struct {
    bytes: S,
    sections: []const Section,
    symbols: S = "",
    names: S = "",
    /// Offset, length and the section that they change.
    relocations: []const struct { usize, usize, u32 } = &.{},
};
const Symbol = struct {
    name: S,
    local: bool,
    weak: bool,
    section: u16,
    value: u64,
    len: u64,

    const undefined_section = 0;
    const absolute = 0xfff1;
    /// A variable of C without a value. The linker makes one of all with its name, and `value` is the alignment.
    const common = 0xfff2;
    const reserved = 0xff00;
};
const Definition = struct {
    object: u32,
    symbol: u32,
    /// A stronger one replaces a weaker one. Only two of the last are an error.
    strength: enum(u2) { weak, common, strong },
    /// Of a common one: its place among the bytes without a value.
    at: u64 = 0,
    len: u64 = 0,
    alignment: u64 = 1,
};

fn int(comptime T: type, bytes: S, at: u64) error{InvalidLibrary}!T {
    return std.mem.readInt(T, (try part(bytes, at, @sizeOf(T)))[0..@sizeOf(T)], .little);
}
fn part(bytes: S, at: u64, len: u64) error{InvalidLibrary}!S {
    if (at > bytes.len or len > bytes.len - at) return error.InvalidLibrary;
    return bytes[@intCast(at)..][0..@intCast(len)];
}
fn text(bytes: S, at: u64) error{InvalidLibrary}!S {
    if (at >= bytes.len) return error.InvalidLibrary;
    const rest = bytes[@intCast(at)..];
    return rest[0 .. std.mem.indexOfScalar(u8, rest, 0) orelse return error.InvalidLibrary];
}

const Relocation = struct {
    at: u64,
    symbol: u32,
    kind: Kind,
    addend: i64,

    /// Of x86-64.
    const Kind = enum(u32) {
        none = 0,
        @"64" = 1,
        pc32 = 2,
        plt32 = 4,
        gotpcrel = 9,
        @"32" = 10,
        @"32s" = 11,
        gotpcrelx = 41,
        rex_gotpcrelx = 42,

        fn slot(k: Kind) bool {
            return switch (k) {
                .gotpcrel, .gotpcrelx, .rex_gotpcrelx => true,
                .none, .@"64", .pc32, .plt32, .@"32", .@"32s" => false,
            };
        }
    };
    const size = 24;
    fn read(bytes: S, at: usize) !Relocation {
        const info = try int(u64, bytes, at + 8);
        return .{
            .at = try int(u64, bytes, at),
            .symbol = @intCast(info >> 32),
            .kind = std.enums.fromInt(Kind, @as(u32, @truncate(info))) orelse return error.UnsupportedRelocation,
            .addend = @bitCast(try int(u64, bytes, at + 16)),
        };
    }
};

pub const Libraries = struct {
    /// Whole files, in the order in which they are searched.
    files: []const S,
    /// After an error, the symbol that it is about.
    about: S = "",
};

pub const Linker = struct {
    a: A,
    libraries: *Libraries,
    objects: std.ArrayList(Object) = .empty,
    definitions: std.StringArrayHashMapUnmanaged(Definition) = .empty,
    /// Every name that was asked for.
    wanted: std.StringArrayHashMapUnmanaged(void) = .empty,
    members: std.AutoHashMapUnmanaged([2]u64, void) = .empty,
    parts: Parts = .initFill(.{}),
    /// The entries of `.eh_frame` in the members: object, section and place. A panic starts in the unwinder, which is one.
    frames: std.ArrayList([3]u32) = .empty,
    /// Slots with the address of a symbol of an object.
    slots: std.AutoArrayHashMapUnmanaged([2]u32, void) = .empty,

    pub fn want(l: *Linker, name: S) !void {
        try l.wanted.put(l.a, name, {});
    }

    /// Brings in members until nothing more is asked for.
    pub fn close(l: *Linker) !void {
        const Index = std.StringHashMapUnmanaged(u64);
        const indexes = try l.a.alloc(Index, l.libraries.files.len);
        for (indexes, l.libraries.files) |*to, file| to.* = try index(l.a, file);
        var i: usize = 0;
        while (i < l.wanted.count()) : (i += 1) {
            const name = l.wanted.keys()[i];
            if (l.definitions.contains(name)) continue;
            for (indexes, l.libraries.files, 0..) |names, file, number| {
                const at = names.get(name) orelse continue;
                if ((try l.members.getOrPut(l.a, .{ number, at })).found_existing) return error.InvalidLibrary;
                l.libraries.about = name;
                try l.add(try member(file, at));
                break;
            }
        }
        l.libraries.about = "";
        for (l.definitions.values()) |*d| if (d.strength == .common) {
            const place = l.parts.getPtr(.bss);
            d.at = std.mem.alignForward(u64, place.len, d.alignment);
            place.* = .{ .len = d.at + d.len, .alignment = @max(place.alignment, d.alignment) };
        };
    }

    /// Names in a library and the members that define them. The first of two members counts.
    fn index(a: A, file: S) !std.StringHashMapUnmanaged(u64) {
        const magic = "!<arch>\n";
        if (!std.mem.startsWith(u8, file, magic)) return error.InvalidLibrary;
        var names: std.StringHashMapUnmanaged(u64) = .empty;
        if (file.len == magic.len) return names;
        // Only GNU's index is known. The one with 64-bit offsets is for libraries over 4 GiB.
        if (!std.mem.startsWith(u8, file[magic.len..], "/ ")) return error.LibraryWithoutIndex;
        const table = try member(file, magic.len);
        const count = std.mem.readInt(u32, (try part(table, 0, 4))[0..4], .big);
        var at = 4 + 4 * @as(u64, count);
        for (0..count) |i| {
            const name = try text(table, at);
            at += name.len + 1;
            const slot = try names.getOrPut(a, name);
            if (!slot.found_existing) slot.value_ptr.* = std.mem.readInt(u32, (try part(table, 4 + 4 * i, 4))[0..4], .big);
        }
        return names;
    }

    fn member(file: S, at: u64) !S {
        const header = try part(file, at, 60);
        if (!std.mem.eql(u8, header[58..60], "`\n")) return error.InvalidLibrary;
        const len = std.fmt.parseInt(u64, std.mem.trimEnd(u8, header[48..58], " "), 10) catch return error.InvalidLibrary;
        return part(file, at + 60, len);
    }

    fn add(l: *Linker, bytes: S) !void {
        const relocatable = 1;
        const x86_64 = 62;
        if (!std.mem.startsWith(u8, bytes, "\x7fELF\x02\x01\x01")) return error.InvalidLibrary;
        if (try int(u16, bytes, 16) != relocatable or try int(u16, bytes, 18) != x86_64) return error.InvalidLibrary;
        const table = try int(u64, bytes, 40);
        const count = try int(u16, bytes, 60);
        if (try int(u16, bytes, 58) != 64 or count == 0) return error.InvalidLibrary;
        const headers = try part(bytes, table, 64 * @as(u64, count));
        const sections = try l.a.alloc(Section, count);
        var object: Object = .{ .bytes = bytes, .sections = sections };
        const names = try contents(bytes, headers, try int(u16, bytes, 62));
        for (sections, 0..) |*s, i| {
            s.* = .{};
            const h = headers[64 * i ..][0..64];
            const kind = try int(u32, h, 4);
            const flags = try int(u64, h, 8);
            switch (kind) {
                std.elf.SHT_SYMTAB => {
                    object.symbols = try contents(bytes, headers, i);
                    object.names = try contents(bytes, headers, try int(u32, h, 40));
                },
                std.elf.SHT_PROGBITS, std.elf.SHT_NOBITS, unwind_section => if (flags & std.elf.SHF_ALLOC != 0) {
                    if (std.mem.eql(u8, try text(names, try int(u32, h, 0)), ".eh_frame")) try l.framed(try contents(bytes, headers, i), @intCast(i));
                    if (flags & std.elf.SHF_TLS != 0) return error.ThreadLocalInLibrary;
                    const to: Part = if (kind == std.elf.SHT_NOBITS) .bss else if (flags & std.elf.SHF_EXECINSTR != 0) .code else if (flags & std.elf.SHF_WRITE != 0) .data else .rodata;
                    const alignment = @max(1, try int(u64, h, 48));
                    if (!std.math.isPowerOfTwo(alignment) or alignment > 4096) return error.InvalidLibrary;
                    const len = try int(u64, h, 32);
                    if (len > std.math.maxInt(i32)) return error.ImageTooLarge;
                    if (to != .bss) _ = try contents(bytes, headers, i);
                    const place = l.parts.getPtr(to);
                    s.* = .{ .part = to, .at = std.mem.alignForward(u64, place.len, alignment), .offset = @intCast(try int(u64, h, 24)), .len = @intCast(len) };
                    place.* = .{ .len = s.at + len, .alignment = @max(place.alignment, alignment) };
                },
                std.elf.SHT_INIT_ARRAY, std.elf.SHT_FINI_ARRAY, std.elf.SHT_PREINIT_ARRAY => return error.StartFunctionInLibrary,
                else => {},
            }
        }
        const number: u32 = @intCast(l.objects.items.len);
        for (0..object.symbols.len / 24) |i| {
            const s = try symbol(&object, i);
            if (s.local or s.section == Symbol.undefined_section) continue;
            const common = s.section == Symbol.common;
            if (s.section >= Symbol.reserved and s.section != Symbol.absolute and !common) return error.UnsupportedSymbol;
            if (common and (!std.math.isPowerOfTwo(s.value) or s.value > 4096 or s.len > std.math.maxInt(i32))) return error.InvalidLibrary;
            var new: Definition = .{ .object = number, .symbol = @intCast(i), .strength = if (common) .common else if (s.weak) .weak else .strong };
            if (common) {
                new.len = s.len;
                new.alignment = s.value;
            }
            const slot = try l.definitions.getOrPut(l.a, s.name);
            if (slot.found_existing) {
                const old = slot.value_ptr;
                if (old.strength == .strong and new.strength == .strong) {
                    l.libraries.about = s.name;
                    return error.DuplicateSymbol;
                }
                if (old.strength == .common and common) {
                    old.len = @max(old.len, new.len);
                    old.alignment = @max(old.alignment, new.alignment);
                    continue;
                }
                if (@backingInt(old.strength) >= @backingInt(new.strength)) continue;
            }
            slot.value_ptr.* = new;
        }
        // What only a part that is left out refers to is not needed.
        var relocations: std.ArrayList(@typeInfo(@TypeOf(object.relocations)).pointer.child) = .empty;
        for (0..count) |i| {
            const h = headers[64 * i ..][0..64];
            if (try int(u32, h, 4) != std.elf.SHT_RELA) continue;
            const target = try int(u32, h, 44);
            if (target >= count or sections[target].part == null) continue;
            const list = try contents(bytes, headers, i);
            try relocations.append(l.a, .{ @intCast(try int(u64, h, 24)), list.len / Relocation.size, target });
            for (0..list.len / Relocation.size) |n| {
                const r = try Relocation.read(list, n * Relocation.size);
                if (r.kind == .none) continue;
                const s = try symbol(&object, r.symbol);
                if (r.kind.slot()) try l.slots.put(l.a, .{ number, r.symbol }, {});
                if (!s.local and !(s.weak and s.section == Symbol.undefined_section)) try l.want(s.name);
            }
        }
        object.relocations = relocations.items;
        try l.objects.append(l.a, object);
    }

    /// Clang's kind for `.eh_frame`. Gcc's is that of all bytes.
    const unwind_section = 0x7000_0001;

    /// Notes the entries of functions in one `.eh_frame`.
    fn framed(l: *Linker, bytes: S, section: u32) !void {
        var at: u64 = 0;
        while (at + 4 <= bytes.len) {
            const len = try int(u32, bytes, at);
            // An end, and a 64-bit length, which no compiler writes.
            if (len == 0) {
                at += 4;
                continue;
            }
            if (len == std.math.maxInt(u32)) return error.UnsupportedFrame;
            const body = try part(bytes, at + 4, len);
            const back = try int(u32, body, 0);
            if (back != 0) {
                if (back > at + 4) return error.InvalidLibrary;
                if (try encoding(bytes, at + 4 - back) != pcrel_sdata4) return error.UnsupportedFrame;
                try l.frames.append(l.a, .{ @intCast(l.objects.items.len), section, @intCast(at) });
            }
            at += 4 + @as(u64, len);
        }
    }
    const pcrel_sdata4 = 0x1b;

    /// How the entries that share the record at `at` write addresses.
    fn encoding(bytes: S, at: u64) !u8 {
        const record = try part(bytes, at + 4, try int(u32, bytes, at));
        if (try int(u32, record, 0) != 0 or try int(u8, record, 4) != 1) return error.UnsupportedFrame;
        const letters = try text(record, 5);
        if (!std.mem.startsWith(u8, letters, "z")) return error.UnsupportedFrame;
        // Two alignments, the column of the return address, and the length of what follows. Each fits a byte.
        var next: u64 = 5 + letters.len + 1;
        for (0..4) |_| {
            if (try int(u8, record, next) >= 0x80) return error.UnsupportedFrame;
            next += 1;
        }
        for (letters[1..]) |letter| switch (letter) {
            'R' => return int(u8, record, next),
            'L' => next += 1,
            'P' => next += if (try int(u8, record, next) & 7 == 3) 5 else return error.UnsupportedFrame,
            'S' => {},
            else => return error.UnsupportedFrame,
        };
        return error.UnsupportedFrame;
    }

    pub const Framed = struct {
        function: u64,
        entry: u64,
        fn before(_: void, x: Framed, y: Framed) bool {
            return x.function < y.function;
        }
    };

    /// The functions with a frame and the entries that say it, by address. After `write`.
    pub fn frameRows(l: *const Linker, image: S, places: *const Places) ![]const Framed {
        const out = try l.a.alloc(Framed, l.frames.items.len);
        const place = places.parts.get(.rodata);
        for (out, l.frames.items) |*to, f| {
            const at = l.objects.items[f[0]].sections[f[1]].at + f[2];
            const start = place.address + at + 8;
            to.* = .{ .entry = start - 8, .function = start +% @as(u64, @bitCast(@as(i64, try int(i32, image, place.at + at + 8)))) };
        }
        std.mem.sort(Framed, out, {}, Framed.before);
        return out;
    }

    fn contents(bytes: S, headers: S, i: usize) !S {
        const h = try part(headers, 64 * @as(u64, i), 64);
        return part(bytes, try int(u64, h, 24), try int(u64, h, 32));
    }

    fn symbol(o: *const Object, i: usize) !Symbol {
        const s = try part(o.symbols, 24 * @as(u64, i), 24);
        const bind = s[4] >> 4;
        if (bind > 2 and bind != 10) return error.UnsupportedSymbol;
        // The address of such a function is known only once the program runs.
        if (s[4] & 15 == std.elf.STT_GNU_IFUNC) return error.UnsupportedSymbol;
        return .{ .name = try text(o.names, try int(u32, s, 0)), .local = bind == 0, .weak = bind == 2, .section = try int(u16, s, 6), .value = try int(u64, s, 8), .len = try int(u64, s, 16) };
    }

    fn within(o: *const Object, s: Symbol, places: *const Places) !u64 {
        if (s.section == Symbol.absolute) return s.value;
        if (s.section >= o.sections.len) return error.InvalidLibrary;
        const section = o.sections[s.section];
        return places.parts.get(section.part orelse return error.DiscardedSection).address +% section.at +% s.value;
    }

    /// Null when nothing defines it.
    pub fn address(l: *const Linker, name: S, places: *const Places) !?u64 {
        if (l.definitions.get(name)) |d| {
            if (d.strength == .common) return places.parts.get(.bss).address + d.at;
            const o = &l.objects.items[d.object];
            return try within(o, try symbol(o, d.symbol), places);
        }
        for (places.own) |o| if (std.mem.eql(u8, o[0], name)) return o[1];
        return null;
    }

    fn resolve(l: *const Linker, o: *const Object, i: u32, places: *const Places) !u64 {
        const s = try symbol(o, i);
        if (s.local) return within(o, s, places);
        if (try l.address(s.name, places)) |at| return at;
        if (s.weak) return 0;
        l.libraries.about = s.name;
        return error.UndefinedSymbol;
    }

    /// Copies all members into the image and fills in their references.
    pub fn write(l: *const Linker, image: []u8, places: *const Places) !void {
        for (l.slots.keys(), 0..) |key, i| {
            std.mem.writeInt(u64, image[places.got.at + 8 * i ..][0..8], try l.resolve(&l.objects.items[key[0]], key[1], places), .little);
        }
        for (l.objects.items, 0..) |*o, number| {
            for (o.sections) |s| if (s.part) |to| if (to != .bss) {
                @memcpy(image[places.parts.get(to).at + @as(usize, @intCast(s.at)) ..][0..s.len], o.bytes[s.offset..][0..s.len]);
            };
            for (o.relocations) |list| {
                const s = o.sections[list[2]];
                if (s.part.? == .bss) return error.InvalidLibrary;
                const place = places.parts.get(s.part.?);
                const out = image[place.at + @as(usize, @intCast(s.at)) ..][0..s.len];
                for (0..list[1]) |n| {
                    const r = try Relocation.read(o.bytes, list[0] + n * Relocation.size);
                    if (r.kind == .none) continue;
                    const target = if (r.kind.slot())
                        places.got.address + 8 * @as(u64, l.slots.getIndex(.{ @intCast(number), r.symbol }).?)
                    else
                        try l.resolve(o, r.symbol, places);
                    const value = @as(i64, @bitCast(target)) +% r.addend;
                    const from: i64 = @intCast(place.address + s.at + r.at);
                    _ = try part(out, r.at, if (r.kind == .@"64") 8 else 4);
                    const at: usize = @intCast(r.at);
                    switch (r.kind) {
                        .none => unreachable,
                        .@"64" => std.mem.writeInt(i64, out[at..][0..8], value, .little),
                        .@"32" => std.mem.writeInt(u32, out[at..][0..4], std.math.cast(u32, value) orelse return error.ImageTooLarge, .little),
                        .@"32s" => std.mem.writeInt(i32, out[at..][0..4], std.math.cast(i32, value) orelse return error.ImageTooLarge, .little),
                        .pc32, .plt32, .gotpcrel, .gotpcrelx, .rex_gotpcrelx => std.mem.writeInt(i32, out[at..][0..4], std.math.cast(i32, value - from) orelse return error.ImageTooLarge, .little),
                    }
                }
            }
        }
    }
};
