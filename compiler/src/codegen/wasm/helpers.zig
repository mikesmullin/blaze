//! What WebAssembly has no instruction for and no crate defines, as functions of the module that needs them.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const A = std.mem.Allocator;
const B = ssa.SsaBuilder;
const V = ssa.ValueId;

pub const Helper = enum {
    umulh,
    smulh,
    sdiv,
    memchr,
    memcmp,
    strlen,

    pub fn needs(h: Helper) []const Helper {
        return switch (h) {
            .umulh, .smulh, .sdiv, .memchr, .memcmp, .strlen => &.{},
        };
    }
};

/// Every parameter and result is an i64.
pub fn build(a: A, which: Helper) !ssa.Function {
    const count: usize = switch (which) {
        .umulh, .smulh, .sdiv => 2,
        .memchr, .memcmp => 3,
        .strlen => 1,
    };
    var b = try B.init(a, "blaze." ++ "helper", ([_]ssa.IrType{ .u64, .u64, .u64 })[0..count], .u64);
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    var p: [3]V = undefined;
    for (p[0..count], 0..) |*v, i| v.* = try b.param(@intCast(i));
    switch (which) {
        .umulh => try b.ret(try high(&b, p[0], p[1])),
        .smulh => {
            const top = try b.constU64(63);
            const first = try b.bitAnd(try b.asr(p[0], top), p[1]);
            const second = try b.bitAnd(try b.asr(p[1], top), p[0]);
            try b.ret(try b.sub(try b.sub(try high(&b, p[0], p[1]), first), second));
        },
        .sdiv => {
            // The least number by -1 traps, and wraps here.
            const minus = try b.createBlock();
            const plain = try b.createBlock();
            try b.branch(try b.cmp(.cmp_eq, p[1], try b.constU64(std.math.maxInt(u64))), minus, plain);
            try b.sealBlock(minus);
            try b.sealBlock(plain);
            b.switchToBlock(minus);
            try b.ret(try b.sub(try b.constU64(0), p[0]));
            b.switchToBlock(plain);
            try b.ret(try b.sdiv(p[0], p[1]));
        },
        .memchr => try scan(&b, p[0], p[1], p[2]),
        .strlen => try scan(&b, p[0], try b.constU64(0), null),
        .memcmp => try compare(&b, p),
    }
    return b.finish();
}

fn high(b: *B, x: V, y: V) !V {
    const mask = try b.constU64(0xffffffff);
    const half = try b.constU64(32);
    const x0 = try b.bitAnd(x, mask);
    const x1 = try b.lsr(x, half);
    const y0 = try b.bitAnd(y, mask);
    const y1 = try b.lsr(y, half);
    const middle = try b.add(try b.mul(x1, y0), try b.lsr(try b.mul(x0, y0), half));
    const rest = try b.add(try b.mul(x0, y1), try b.bitAnd(middle, mask));
    return b.add(try b.add(try b.mul(x1, y1), try b.lsr(middle, half)), try b.lsr(rest, half));
}

/// Where `needle` is first, or all ones after `len` bytes without it.
fn scan(b: *B, ptr: V, needle: V, len: ?V) !void {
    const byte = try b.bitAnd(needle, try b.constU64(0xff));
    const head = try b.createBlock();
    const body = try b.createBlock();
    const next = try b.createBlock();
    const found = try b.createBlock();
    const missing = try b.createBlock();
    try b.writeVar(0, 0, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    if (len) |n| try b.branch(try b.cmp(.cmp_ult, i, n), body, missing) else try b.jump(body);
    try b.sealBlock(body);
    try b.sealBlock(missing);
    b.switchToBlock(body);
    try b.branch(try b.cmp(.cmp_eq, try b.load8(try b.add(ptr, i), 0), byte), found, next);
    try b.sealBlock(next);
    try b.sealBlock(found);
    b.switchToBlock(next);
    try b.writeVar(0, next, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(found);
    try b.ret(i);
    b.switchToBlock(missing);
    try b.ret(try b.constU64(std.math.maxInt(u64)));
}

fn compare(b: *B, p: [3]V) !void {
    const words = try b.createBlock();
    const word = try b.createBlock();
    const bytes = try b.createBlock();
    const byte = try b.createBlock();
    const next = try b.createBlock();
    const differ = try b.createBlock();
    const same = try b.createBlock();
    const eight = try b.constU64(8);
    try b.writeVar(0, 0, try b.constU64(0));
    try b.jump(words);
    b.switchToBlock(words);
    const i = try b.readVar(0, words);
    try b.branch(try b.cmp(.cmp_ule, try b.add(i, eight), p[2]), word, bytes);
    try b.sealBlock(word);
    b.switchToBlock(word);
    const equal = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, try b.load64(try b.add(p[0], i), 0), try b.load64(try b.add(p[1], i), 0)), equal, bytes);
    try b.sealBlock(equal);
    b.switchToBlock(equal);
    try b.writeVar(0, equal, try b.add(i, eight));
    try b.jump(words);
    try b.sealBlock(words);
    b.switchToBlock(bytes);
    const k = try b.readVar(0, bytes);
    try b.branch(try b.cmp(.cmp_ult, k, p[2]), byte, same);
    try b.sealBlock(byte);
    try b.sealBlock(same);
    b.switchToBlock(byte);
    const x = try b.load8(try b.add(p[0], k), 0);
    const y = try b.load8(try b.add(p[1], k), 0);
    try b.branch(try b.cmp(.cmp_eq, x, y), next, differ);
    try b.sealBlock(next);
    try b.sealBlock(differ);
    b.switchToBlock(next);
    try b.writeVar(0, next, try b.add(k, try b.constU64(1)));
    try b.jump(bytes);
    try b.sealBlock(bytes);
    b.switchToBlock(differ);
    try b.ret(try b.bitAnd(try b.sub(x, y), try b.constU64(0xffffffff)));
    b.switchToBlock(same);
    try b.ret(try b.constU64(0));
}
