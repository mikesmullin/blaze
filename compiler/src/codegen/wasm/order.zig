//! WebAssembly has no jumps, only nested blocks and loops to leave or repeat. This puts the blocks of a function
//! in an order where every loop lies in one piece and every other edge goes forward.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const A = std.mem.Allocator;
const NONE = ssa.NONE;

/// A place that jumps on to the block that the label local names. A loop with several entries gets one as its only entry.
pub const Dispatch = struct { cases: []Case };
pub const Case = struct { block: u32, next: u32 };
const Loop = struct { header: u32, parent: u32 };

pub const Order = struct {
    /// Blocks, and from `blocks` on dispatches.
    nodes: []const u32,
    position: []const u32,
    blocks: u32,
    /// Where each edge of a block goes first. Differs from the block it names if a dispatch lies between.
    next: []const [2]u32,
    dispatches: []const Dispatch,
    /// What the label local holds on the way to a block through a dispatch.
    label: []const u32,
    labels: u32,
    /// For the header of a loop the position after its last node, else 0.
    ends: []const u32,

    pub fn backward(o: *const Order, from: u32, to: u32) bool {
        return o.position[to] <= o.position[from];
    }
};

pub fn successors(f: *const ssa.Function, b: u32) [2]u32 {
    const x = f.terminator(b);
    return switch (x.op.terminator() orelse return .{ NONE, NONE }) {
        // Nothing unwinds.
        .jump, .unwind => .{ NONE, x.aux },
        .branch => .{ x.rhs, x.aux },
        .ret, .trap => .{ NONE, NONE },
    };
}

const Work = struct {
    a: A,
    blocks: u32,
    next: [][2]u32,
    dispatches: std.ArrayList(Dispatch) = .empty,
    loops: std.ArrayList(Loop) = .empty,
    label: []u32,
    labels: u32 = 0,
    /// By node: the innermost loop around it, for a header its own.
    loop: std.ArrayList(u32) = .empty,
    region: std.ArrayList(u32) = .empty,
    component: std.ArrayList(u32) = .empty,
    index: std.ArrayList(u32) = .empty,
    low: std.ArrayList(u32) = .empty,
    regions: u32 = 0,

    fn node(w: *Work) !u32 {
        inline for (.{ &w.loop, &w.region, &w.component, &w.index, &w.low }) |list| try list.append(w.a, NONE);
        return @intCast(w.loop.items.len - 1);
    }
    fn degree(w: *const Work, n: u32) usize {
        return if (n < w.blocks) 2 else w.dispatches.items[n - w.blocks].cases.len;
    }
    fn edge(w: *const Work, n: u32, i: usize) *u32 {
        return if (n < w.blocks) &w.next[n][i] else &w.dispatches.items[n - w.blocks].cases[i].next;
    }

    /// Finds the loops among `nodes`. Edges to `header` repeat the loop that they are the body of.
    fn split(w: *Work, nodes: []const u32, header: u32, parent: u32) !void {
        w.regions += 1;
        const region = w.regions;
        for (nodes) |n| {
            w.region.items[n] = region;
            w.index.items[n] = NONE;
            w.component.items[n] = NONE;
        }
        const Frame = struct { node: u32, edge: usize };
        var frames: std.ArrayList(Frame) = .empty;
        var stack: std.ArrayList(u32) = .empty;
        var found: std.ArrayList([]u32) = .empty;
        var counter: u32 = 0;
        var components: u32 = 0;
        for (nodes) |root| {
            if (w.index.items[root] != NONE) continue;
            try frames.append(w.a, .{ .node = root, .edge = 0 });
            while (frames.items.len != 0) {
                const top = &frames.items[frames.items.len - 1];
                const n = top.node;
                if (top.edge == 0) {
                    w.index.items[n] = counter;
                    w.low.items[n] = counter;
                    counter += 1;
                    try stack.append(w.a, n);
                }
                if (top.edge < w.degree(n)) {
                    const to = w.edge(n, top.edge).*;
                    top.edge += 1;
                    if (to == NONE or to == header or w.region.items[to] != region) {
                        // A node of degree zero would be entered again at edge zero.
                    } else if (w.index.items[to] == NONE) {
                        try frames.append(w.a, .{ .node = to, .edge = 0 });
                    } else if (w.component.items[to] == NONE) w.low.items[n] = @min(w.low.items[n], w.index.items[to]);
                    continue;
                }
                _ = frames.pop();
                if (frames.items.len != 0) {
                    const up = frames.items[frames.items.len - 1].node;
                    w.low.items[up] = @min(w.low.items[up], w.low.items[n]);
                }
                if (w.low.items[n] != w.index.items[n]) continue;
                var from = stack.items.len;
                while (true) {
                    from -= 1;
                    w.component.items[stack.items[from]] = components;
                    if (stack.items[from] == n) break;
                }
                components += 1;
                var again = stack.items.len - from > 1;
                if (!again) for (0..w.degree(n)) |i| {
                    if (w.edge(n, i).* == n and n != header) again = true;
                };
                if (again) try found.append(w.a, try w.a.dupe(u32, stack.items[from..]));
                stack.items.len = from;
            }
        }
        if (found.items.len == 0) return;
        // Before the regions inside overwrite the columns.
        var entered: std.AutoHashMapUnmanaged(u32, void) = .empty;
        if (header == NONE) try entered.put(w.a, 0, {});
        for (nodes) |n| for (0..w.degree(n)) |i| {
            const to = w.edge(n, i).*;
            if (to == NONE or to == header or w.region.items[to] != region) continue;
            if (w.component.items[to] != w.component.items[n]) try entered.put(w.a, to, {});
        };
        for (found.items) |members| {
            var entries: std.ArrayList(u32) = .empty;
            for (members) |n| if (entered.contains(n)) try entries.append(w.a, n);
            if (entries.items.len == 0) return error.UnsupportedControlFlow;
            std.mem.sort(u32, entries.items, {}, std.sort.asc(u32));
            const own: u32 = @intCast(w.loops.items.len);
            var body = members;
            var head = entries.items[0];
            if (entries.items.len > 1) {
                if (head == 0) return error.UnsupportedControlFlow;
                head = try w.node();
                const cases = try w.a.alloc(Case, entries.items.len);
                for (nodes) |n| for (0..w.degree(n)) |i| {
                    const to = w.edge(n, i);
                    if (to.* != NONE and to.* != header and std.mem.findScalar(u32, entries.items, to.*) != null) to.* = head;
                };
                for (cases, entries.items) |*c, n| {
                    c.* = .{ .block = n, .next = n };
                    if (n >= w.blocks) return error.UnsupportedControlFlow;
                    if (w.label[n] == NONE) {
                        w.label[n] = w.labels;
                        w.labels += 1;
                    }
                }
                try w.dispatches.append(w.a, .{ .cases = cases });
                body = try std.mem.concat(w.a, u32, &.{ members, &.{head} });
            }
            try w.loops.append(w.a, .{ .header = head, .parent = parent });
            for (body) |n| w.loop.items[n] = own;
            try w.split(body, head, own);
        }
    }

    fn repeats(w: *const Work, from: u32, to: u32) bool {
        const own = w.loop.items[to];
        if (own == NONE or w.loops.items[own].header != to) return false;
        var l = w.loop.items[from];
        while (l != NONE) : (l = w.loops.items[l].parent) if (l == own) return true;
        return false;
    }
};

/// `a` is an arena.
pub fn arrange(a: A, f: *const ssa.Function) !Order {
    const n: u32 = @intCast(f.blocks.items.len);
    var w: Work = .{ .a = a, .blocks = n, .next = try a.alloc([2]u32, n), .label = try a.alloc(u32, n) };
    @memset(w.label, NONE);
    for (w.next, 0..) |*to, b| {
        _ = try w.node();
        to.* = successors(f, @intCast(b));
    }
    // What nothing reaches has no place.
    var reached: std.ArrayList(u32) = .empty;
    const seen = try a.alloc(bool, n);
    @memset(seen, false);
    seen[0] = true;
    try reached.append(a, 0);
    var i: usize = 0;
    while (i < reached.items.len) : (i += 1) for (w.next[reached.items[i]]) |to| if (to != NONE and !seen[to]) {
        seen[to] = true;
        try reached.append(a, to);
    };
    try w.split(reached.items, NONE, NONE);
    for (w.dispatches.items, 0..) |_, d| try reached.append(a, n + @as(u32, @intCast(d)));

    const total = w.loop.items.len;
    const waits = try a.alloc(u32, total);
    @memset(waits, 0);
    for (reached.items) |from| for (0..w.degree(from)) |e| {
        const to = w.edge(from, e).*;
        if (to != NONE and !w.repeats(from, to)) waits[to] += 1;
    };
    const position = try a.alloc(u32, total);
    @memset(position, NONE);
    const ends = try a.alloc(u32, total);
    @memset(ends, 0);
    var nodes: std.ArrayList(u32) = .empty;
    const Active = struct { loop: u32, ready: std.ArrayList(u32) = .empty };
    var active: std.ArrayList(Active) = .empty;
    try active.append(a, .{ .loop = NONE });
    try active.items[0].ready.append(a, 0);
    while (active.items.len != 0) {
        const top = &active.items[active.items.len - 1];
        const node = top.ready.pop() orelse {
            if (top.loop != NONE) ends[w.loops.items[top.loop].header] = @intCast(nodes.items.len);
            _ = active.pop();
            continue;
        };
        position[node] = @intCast(nodes.items.len);
        try nodes.append(a, node);
        const own = w.loop.items[node];
        if (own != NONE and w.loops.items[own].header == node) try active.append(a, .{ .loop = own });
        // The last one in is the next one out: what ends at once, so that it needs no block around the rest.
        for ([_]bool{ false, true }) |last| for (0..w.degree(node)) |e| {
            const to = w.edge(node, e).*;
            if (to == NONE or w.repeats(node, to)) continue;
            const stops = to < n and w.next[to][0] == NONE and w.next[to][1] == NONE;
            if (stops != last) continue;
            waits[to] -= 1;
            if (waits[to] != 0) continue;
            const l = w.loop.items[to];
            const around = if (l != NONE and w.loops.items[l].header == to) w.loops.items[l].parent else l;
            var k = active.items.len;
            while (k != 0) {
                k -= 1;
                if (active.items[k].loop == around) break;
            } else return error.UnsupportedControlFlow;
            try active.items[k].ready.append(a, to);
        };
    }
    if (nodes.items.len != reached.items.len) return error.UnsupportedControlFlow;
    return .{ .nodes = nodes.items, .position = position, .blocks = n, .next = w.next, .dispatches = w.dispatches.items, .label = w.label, .labels = w.labels, .ends = ends };
}

/// A `block` or `loop` around the nodes from `start` up to `end`.
pub const Scope = struct { start: u32, end: u32, loop: bool };

/// Which edge of a node goes on to the node right after it without a branch, if one does.
pub fn falls(o: *const Order, node: u32) ?usize {
    if (node >= o.blocks) return null;
    for ([_]usize{ 1, 0 }) |e| {
        const to = o.next[node][e];
        if (to != NONE and o.position[to] == o.position[node] + 1) return e;
    }
    return null;
}

/// The scopes in the order in which they open. They nest.
pub fn scopes(a: A, o: *const Order) ![]const Scope {
    const n = o.nodes.len;
    const first = try a.alloc(u32, n);
    @memset(first, NONE);
    for (o.nodes, 0..) |node, p| {
        if (node >= o.blocks) {
            for (o.dispatches[node - o.blocks].cases) |c| {
                const t = o.position[c.next];
                if (t > p) first[t] = @min(first[t], @as(u32, @intCast(p)));
            }
            continue;
        }
        const through = falls(o, node);
        for (o.next[node], 0..) |to, e| {
            if (to == NONE or through == e) continue;
            const t = o.position[to];
            if (t > p) first[t] = @min(first[t], @as(u32, @intCast(p)));
        }
    }
    const closing = try a.alloc(std.ArrayList(u32), n + 1);
    @memset(closing, .empty);
    // Later headers lie inside earlier ones.
    var at = n;
    while (at != 0) {
        at -= 1;
        const end = o.ends[o.nodes[at]];
        if (end != 0) try closing[end].append(a, @intCast(at));
    }
    var all: std.ArrayList(Scope) = .empty;
    var outer: std.ArrayList(Scope) = .empty;
    for (closing, 0..) |list, end| {
        for (list.items) |start| try place(a, &all, &outer, .{ .start = start, .end = @intCast(end), .loop = true });
        if (end < n and first[end] != NONE) try place(a, &all, &outer, .{ .start = first[end], .end = @intCast(end), .loop = false });
    }
    std.mem.sort(Scope, all.items, {}, before);
    return all.items;
}

fn before(_: void, x: Scope, y: Scope) bool {
    if (x.start != y.start) return x.start < y.start;
    if (x.end != y.end) return x.end > y.end;
    return !x.loop and y.loop;
}

fn place(a: A, all: *std.ArrayList(Scope), outer: *std.ArrayList(Scope), wanted: Scope) !void {
    var s = wanted;
    while (outer.items.len != 0) {
        const top = outer.items[outer.items.len - 1];
        if (top.end <= s.start) break;
        if (top.start < s.start) {
            if (s.loop) return error.UnsupportedControlFlow;
            s.start = top.start;
        }
        _ = outer.pop();
    }
    try all.append(a, s);
    try outer.append(a, s);
}
