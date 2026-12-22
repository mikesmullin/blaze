//! The static libraries that build scripts made for a program, or found for it. Only an image that holds its C library
//! can hold them.
const std = @import("std");
const session = @import("../rust/session.zig");
const linked = @import("../rust/mono/linked.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

pub const Archive = struct { name: S, path: S, bytes: S };
pub const Found = union(enum) {
    archives: []const Archive,
    /// What the user has to hear.
    refused: S,
};

const Wanted = struct { name: S, static: bool, exact: bool };

/// `[KIND[:MODIFIERS]=]NAME[:RENAME]`. Null for a framework, which only a Mac has.
fn parse(text: S) error{UnsupportedLinkModifier}!?Wanted {
    const at = std.mem.findScalar(u8, text, '=');
    const how = if (at) |n| text[0..n] else "";
    const name = if (at) |n| text[n + 1 ..] else text;
    var parts = std.mem.splitAny(u8, how, ":,");
    const kind = parts.first();
    if (std.mem.eql(u8, kind, "framework")) return null;
    var out: Wanted = .{ .name = name[0 .. std.mem.findScalar(u8, name, ':') orelse name.len], .static = std.mem.eql(u8, kind, "static"), .exact = false };
    while (parts.next()) |modifier| {
        if (std.mem.eql(u8, modifier, "+verbatim")) {
            out.exact = true;
        } else for ([_]S{ "+bundle", "-bundle", "-whole-archive", "-verbatim", "+as-needed", "-as-needed" }) |plain| {
            if (std.mem.eql(u8, modifier, plain)) break;
        } else return error.UnsupportedLinkModifier;
    }
    return out;
}

/// The directory of a search path, null for one that only finds crates.
fn directory(text: S) ?S {
    const at = std.mem.findScalar(u8, text, '=') orelse return text;
    const kind = text[0..at];
    for ([_]S{ "native", "all" }) |good| if (std.mem.eql(u8, kind, good)) return text[at + 1 ..];
    for ([_]S{ "crate", "dependency", "framework" }) |other| if (std.mem.eql(u8, kind, other)) return null;
    return text;
}

/// Of all that `root` depends on, but not of what only its scripts and macros need.
pub fn find(a: A, io: Io, plan: *const session.Plan, root: usize) !Found {
    var reached: std.AutoArrayHashMapUnmanaged(usize, void) = .empty;
    try reached.put(a, root, {});
    var next: usize = 0;
    while (next < reached.count()) : (next += 1) for (plan.units[reached.keys()[next]].dependencies) |d| {
        if (plan.units[d.unit].target.kind != .proc_macro) try reached.put(a, d.unit, {});
    };
    // A script can name what the script of another crate made.
    var dirs: std.StringArrayHashMapUnmanaged(void) = .empty;
    const scripts = try a.alloc(?usize, next);
    for (scripts, reached.keys()) |*to, unit| {
        to.* = plan.units[unit].build_script;
        const output = plan.scripts[to.* orelse continue] orelse continue;
        for (output.ordered) |item| if (item == .link_search) if (directory(item.link_search)) |dir| try dirs.put(a, dir, {});
    }
    var out: std.StringArrayHashMapUnmanaged(Archive) = .empty;
    for (scripts, reached.keys()) |script, unit| {
        const output = plan.scripts[script orelse continue] orelse continue;
        for (output.ordered) |item| if (item == .link_lib) {
            const want = parse(item.link_lib) catch |err| {
                return .{ .refused = try std.fmt.allocPrint(a, "the script of `{s}` asks for `{s}`: {t}", .{ plan.units[unit].crate_name, item.link_lib, err }) };
            } orelse continue;
            const file = if (want.exact) want.name else try std.mem.concat(a, u8, &.{ "lib", want.name, ".a" });
            for (dirs.keys()) |dir| {
                const path = try std.fs.path.join(a, &.{ dir, file });
                if (out.contains(path)) break;
                const bytes = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(1 << 30)) catch |err| switch (err) {
                    error.FileNotFound, error.NotDir => continue,
                    else => return err,
                };
                try out.put(a, path, .{ .name = want.name, .path = path, .bytes = bytes });
                break;
            } else if (want.static or !linked.platform(want.name)) {
                return .{ .refused = try std.fmt.allocPrint(a, "the script of `{s}` asks for the library {s}, and no directory that a script named has {s}", .{ plan.units[unit].crate_name, want.name, file }) };
            }
        };
    }
    return .{ .archives = out.values() };
}

test "rust.check a script's library has a kind, modifiers and another name" {
    const t = std.testing;
    try t.expectEqualDeep(Wanted{ .name = "x", .static = true, .exact = false }, (try parse("static=x")).?);
    try t.expectEqualDeep(Wanted{ .name = "x", .static = false, .exact = false }, (try parse("x")).?);
    try t.expectEqualDeep(Wanted{ .name = "x", .static = true, .exact = false }, (try parse("static:+bundle,-whole-archive=x:y")).?);
    try t.expectEqualDeep(Wanted{ .name = "x.o", .static = true, .exact = true }, (try parse("static:+verbatim=x.o")).?);
    try t.expectEqual(null, try parse("framework=Security"));
    try t.expectError(error.UnsupportedLinkModifier, parse("static:+whole-archive=x"));
    try t.expectEqualStrings("/d=e", directory("native=/d=e").?);
    try t.expectEqualStrings("/d", directory("/d").?);
    try t.expectEqual(null, directory("dependency=/d"));
}
