#!/usr/bin/env python3
"""
Fast Futoshiki solver for the make.fun "Futoshiki Blitz" bounty.

Confirmed brief format
----------------------
Input (stdin, or each /input/<id>.in file):
    T
    For each puzzle:
        N K
        N lines of N integers (0 = empty, 1..N = given)
        K lines: r1 c1 r2 c2   (0-indexed, grid[r1][c1] < grid[r2][c2])

Output (stdout, or each /output/<id>.out file):
    For each puzzle, N lines of space-separated integers.
    No blank line between puzzles.

Algorithm
---------
Bitmask domains (bit v-1 set <=> value v still possible) with
  * inequality-chain bound tightening (longest paths in the "<" DAG),
  * arc consistency on every inequality edge,
  * singleton elimination across row/column peers,
  * hidden singles in dirty rows/columns (light mode, tried first),
  * hidden pairs and naked pairs/triples (strong mode, used on restart
    if light search exceeds its node budget),
  * MRV (minimum remaining values) branching with a degree tie-break.

N is 4..8 per the brief, but nothing here hard-codes that range.
"""

import os
import sys
from itertools import combinations

sys.setrecursionlimit(10000)

# ---------------------------------------------------------------------------
# Per-N structure cache: peers / units / masks are shared across puzzles.
# ---------------------------------------------------------------------------
_STRUCT_CACHE = {}


def _structures(n):
    got = _STRUCT_CACHE.get(n)
    if got is not None:
        return got
    m = n * n
    rows = [[r * n + c for c in range(n)] for r in range(n)]
    cols = [[r * n + c for r in range(n)] for c in range(n)]
    units = rows + cols
    peers = []
    for r in range(n):
        for c in range(n):
            p = set(rows[r]) | set(cols[c])
            p.discard(r * n + c)
            peers.append(tuple(p))
    full = (1 << n) - 1
    # less_mask[x]: bits for values < x ; greater_mask[x]: bits for values > x
    less_mask = [0] * (n + 2)
    greater_mask = [0] * (n + 2)
    for x in range(n + 2):
        less_mask[x] = (1 << max(0, x - 1)) - 1
        greater_mask[x] = full & ~((1 << x) - 1)
    struct = (units, peers, full, less_mask, greater_mask)
    _STRUCT_CACHE[n] = struct
    return struct


def solve_one(n, givens, inequalities):
    """Return a flat list of N*N ints (the solution), or None.

    givens: flat list of N*N ints, 0 = empty.
    inequalities: iterable of (a, b) flat cell indices meaning cell a < cell b.
    """
    units, peers, full, less_mask, greater_mask = _structures(n)
    m = n * n
    edges = list(inequalities)
    adj = [[] for _ in range(m)]          # cell -> [(other, cell_is_smaller)]
    greater_of = [[] for _ in range(m)]   # a -> [b ...] for a < b
    indeg = [0] * m
    degree = [0] * m
    for a, b in edges:
        adj[a].append((b, True))
        adj[b].append((a, False))
        greater_of[a].append(b)
        indeg[b] += 1
        degree[a] += 1
        degree[b] += 1

    domains = [full] * m
    for i, v in enumerate(givens):
        if v:
            domains[i] = 1 << (v - 1)

    # --- Bound tightening from inequality chains ---------------------------
    # lb[i] = 1 + longest chain of "<" ending at i
    # ub[i] = N - longest chain of "<" starting at i
    # Kahn topological order; if the graph has a cycle the puzzle is
    # unsatisfiable, but we simply skip tightening then and let search fail.
    order = []
    indeg_tmp = indeg[:]
    stack = [i for i in range(m) if indeg_tmp[i] == 0]
    while stack:
        u = stack.pop()
        order.append(u)
        for w in greater_of[u]:
            indeg_tmp[w] -= 1
            if indeg_tmp[w] == 0:
                stack.append(w)
    if len(order) == m and edges:
        lb = [1] * m
        for u in order:
            nxt = lb[u] + 1
            for w in greater_of[u]:
                if lb[w] < nxt:
                    lb[w] = nxt
        # ub[u] = min over successors w of (ub[w] - 1), default N.
        ub = [n] * m
        for u in reversed(order):
            best = n
            for w in greater_of[u]:
                cand = ub[w] - 1
                if cand < best:
                    best = cand
            ub[u] = best
        for i in range(m):
            if lb[i] > ub[i]:
                return None
            mask = greater_mask[lb[i] - 1] & less_mask[ub[i] + 1]
            domains[i] &= mask
            if not domains[i]:
                return None

    # --- Propagation --------------------------------------------------------
    def propagate(dom, initial_queue, strong):
        """Mutate dom in place; return False on contradiction.

        Light mode: singleton elimination, inequality arc consistency and
        hidden singles in dirty rows/columns only. Strong mode additionally
        applies hidden pairs and naked pairs/triples.
        """
        singleton_done = bytearray(m)
        inqueue = bytearray(m)
        queue = []
        dirty = set()

        def enqueue(cell):
            if not inqueue[cell]:
                inqueue[cell] = 1
                queue.append(cell)
            dirty.add(cell // n)
            dirty.add(n + cell % n)

        for cell in initial_queue:
            enqueue(cell)
        if len(initial_queue) >= m:
            dirty.update(range(2 * n))

        head = 0
        while True:
            while head < len(queue):
                cell = queue[head]
                head += 1
                inqueue[cell] = 0
                d = dom[cell]
                if not d:
                    return False
                if d & (d - 1) == 0 and not singleton_done[cell]:
                    singleton_done[cell] = 1
                    for peer in peers[cell]:
                        pd = dom[peer]
                        if pd & d:
                            nd = pd & ~d
                            if not nd:
                                return False
                            dom[peer] = nd
                            enqueue(peer)
                for other, cell_is_smaller in adj[cell]:
                    d = dom[cell]
                    od = dom[other]
                    if cell_is_smaller:
                        # cell < other
                        nd = d & less_mask[od.bit_length()]
                        nod = od & greater_mask[(d & -d).bit_length()]
                    else:
                        # other < cell
                        nd = d & greater_mask[(od & -od).bit_length()]
                        nod = od & less_mask[d.bit_length()]
                    if not nd or not nod:
                        return False
                    if nd != d:
                        dom[cell] = nd
                        enqueue(cell)
                    if nod != od:
                        dom[other] = nod
                        enqueue(other)

            if not dirty:
                return True
            scan_units = list(dirty)
            dirty.clear()
            progressed = False
            for ui in scan_units:
                unit = units[ui]
                # Hidden singles via once/twice masks; a value absent from
                # the unit is a contradiction.
                once = 0
                twice = 0
                for cell in unit:
                    d = dom[cell]
                    twice |= once & d
                    once |= d
                if once != full:
                    return False
                hidden = once & ~twice
                while hidden:
                    bit = hidden & -hidden
                    hidden ^= bit
                    for cell in unit:
                        if dom[cell] & bit:
                            if dom[cell] != bit:
                                dom[cell] = bit
                                enqueue(cell)
                                progressed = True
                            break
                if progressed or not strong:
                    continue
                # Strong deductions: hidden pairs, then naked pairs/triples.
                counts = [0] * (n + 1)
                cells_of = [[] for _ in range(n + 1)]
                for cell in unit:
                    d = dom[cell]
                    while d:
                        bit = d & -d
                        v = bit.bit_length()
                        counts[v] += 1
                        cells_of[v].append(cell)
                        d ^= bit
                pair_cells = {}
                for v in range(1, n + 1):
                    if counts[v] == 2:
                        key = (cells_of[v][0], cells_of[v][1])
                        pair_cells.setdefault(key, []).append(v)
                for (c1, c2), vals in pair_cells.items():
                    if len(vals) == 2:
                        keep = (1 << (vals[0] - 1)) | (1 << (vals[1] - 1))
                        for cell in (c1, c2):
                            nd = dom[cell] & keep
                            if not nd:
                                return False
                            if nd != dom[cell]:
                                dom[cell] = nd
                                enqueue(cell)
                                progressed = True
                if progressed:
                    continue
                open_cells = [c for c in unit if dom[c] & (dom[c] - 1)]
                for size in (2, 3):
                    if len(open_cells) <= size:
                        continue
                    for combo in combinations(open_cells, size):
                        union = 0
                        for c in combo:
                            union |= dom[c]
                        if union.bit_count() != size:
                            continue
                        combo_set = set(combo)
                        for c in open_cells:
                            if c in combo_set:
                                continue
                            nd = dom[c] & ~union
                            if not nd:
                                return False
                            if nd != dom[c]:
                                dom[c] = nd
                                enqueue(c)
                                progressed = True
                    if progressed:
                        break
            if not progressed and head >= len(queue) and not dirty:
                return True

    # --- Search -------------------------------------------------------------
    class _RestartStrong(Exception):
        pass

    def search(dom, strong, budget):
        budget[0] -= 1
        if budget[0] < 0:
            raise _RestartStrong
        # MRV cell choice, degree tie-break.
        best = -1
        best_size = n + 1
        best_deg = -1
        for i in range(m):
            size = dom[i].bit_count()
            if 1 < size < best_size or (
                size == best_size and size > 1 and degree[i] > best_deg
            ):
                best = i
                best_size = size
                best_deg = degree[i]
                if size == 2 and degree[i] >= 4:
                    break
        if best < 0:
            return dom

        # Value ordering: least-constraining first, nudged by the
        # direction of inequality clues on this cell.
        values = []
        dd = dom[best]
        while dd:
            bit = dd & -dd
            dd ^= bit
            score = 0
            for peer in peers[best]:
                if dom[peer] & bit:
                    score += 1
            v = bit.bit_length()
            for _, cell_is_smaller in adj[best]:
                score += (v if cell_is_smaller else (n + 1 - v)) * 0.5
            values.append((score, bit))
        values.sort()

        for _, bit in values:
            child = dom[:]
            child[best] = bit
            if propagate(child, [best], strong):
                solved = search(child, strong, budget)
                if solved is not None:
                    return solved
        return None

    base = domains[:]
    try:
        if not propagate(domains, list(range(m)), strong=False):
            return None
        solved = search(domains, strong=False, budget=[250])
    except _RestartStrong:
        domains = base
        if not propagate(domains, list(range(m)), strong=True):
            return None
        solved = search(domains, strong=True, budget=[10 ** 9])
    if solved is None:
        return None
    return [d.bit_length() for d in solved]

# ---------------------------------------------------------------------------
# Parsing / I/O
# ---------------------------------------------------------------------------

def parse_puzzles(data):
    """Parse the confirmed integer format. Returns [(n, givens, edges), ...].

    Falls back to a single puzzle without the leading T if that is the only
    way the token count adds up.
    """
    nums = list(map(int, data.split()))
    if not nums:
        return []

    def parse_from(pos, count):
        puzzles = []
        for _ in range(count):
            if pos + 1 >= len(nums):
                return None
            n, k = nums[pos], nums[pos + 1]
            pos += 2
            if n <= 0 or k < 0:
                return None
            need = n * n + 4 * k
            if pos + need > len(nums):
                return None
            givens = nums[pos:pos + n * n]
            pos += n * n
            edges = []
            for _ in range(k):
                r1, c1, r2, c2 = nums[pos:pos + 4]
                pos += 4
                edges.append((r1 * n + c1, r2 * n + c2))
            puzzles.append((n, givens, edges))
        if pos != len(nums):
            return None
        return puzzles

    puzzles = parse_from(1, nums[0])
    if puzzles is not None:
        return puzzles
    puzzles = parse_from(0, 1)  # no leading T
    if puzzles is not None:
        return puzzles
    raise ValueError("input does not match the expected Futoshiki format")


def render(puzzles):
    out_lines = []
    for n, givens, edges in puzzles:
        solved = solve_one(n, givens, edges)
        if solved is None:
            raise ValueError("puzzle has no solution")
        for r in range(n):
            out_lines.append(" ".join(map(str, solved[r * n:(r + 1) * n])))
    return "\n".join(out_lines) + ("\n" if out_lines else "")


def _stdin_data():
    """Return stdin bytes if data is actually piped in, else b''."""
    try:
        if sys.stdin.isatty():
            return b""
    except Exception:
        pass
    try:
        import select
        ready, _, _ = select.select([sys.stdin.buffer], [], [], 0.05)
        if not ready:
            return b""
    except Exception:
        pass
    return sys.stdin.buffer.read()


def main(argv):
    # Explicit file arguments: main.py in.txt [out.txt]
    if len(argv) >= 2:
        with open(argv[1], "rb") as fh:
            result = render(parse_puzzles(fh.read()))
        if len(argv) >= 3:
            with open(argv[2], "w") as fh:
                fh.write(result)
        else:
            sys.stdout.write(result)
        return 0

    data = _stdin_data()
    if data.strip():
        sys.stdout.write(render(parse_puzzles(data)))
        return 0

    # Batch file mode: /input/<id>.in -> /output/<id>.out
    in_dir = "/input"
    out_dir = "/output"
    names = []
    if os.path.isdir(in_dir):
        names = sorted(f for f in os.listdir(in_dir) if f.endswith(".in"))
    if names:
        os.makedirs(out_dir, exist_ok=True)
        for name in names:
            with open(os.path.join(in_dir, name), "rb") as fh:
                result = render(parse_puzzles(fh.read()))
            out_name = name[:-3] + ".out"
            with open(os.path.join(out_dir, out_name), "w") as fh:
                fh.write(result)
        return 0

    # Nothing piped and no /input files: read stdin to EOF as a last resort.
    data = sys.stdin.buffer.read()
    if data.strip():
        sys.stdout.write(render(parse_puzzles(data)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
