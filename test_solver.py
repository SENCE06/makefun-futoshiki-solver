#!/usr/bin/env python3
"""Self-tests for main.py: official sample, randomised validity, brute-force
cross-check on 4x4, and timing across sizes (including a 9x9 sanity case,
even though the bounty caps N at 8)."""

import random
import subprocess
import sys
import time
from itertools import permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from main import parse_puzzles, render, solve_one  # noqa: E402

HERE = Path(__file__).parent


def check_solution(n, givens, edges, sol):
    assert sol is not None, "solver returned None"
    assert len(sol) == n * n
    want = set(range(1, n + 1))
    for r in range(n):
        assert set(sol[r * n:(r + 1) * n]) == want, f"bad row {r}"
    for c in range(n):
        assert {sol[r * n + c] for r in range(n)} == want, f"bad col {c}"
    for i, v in enumerate(givens):
        if v:
            assert sol[i] == v, "given violated"
    for a, b in edges:
        assert sol[a] < sol[b], "inequality violated"


def random_latin(n, rng):
    """Random Latin square via MRV backtracking on bitmask domains."""
    m = n * n
    full = (1 << n) - 1
    peers = []
    for r in range(n):
        for c in range(n):
            peers.append([r * n + cc for cc in range(n) if cc != c]
                         + [rr * n + c for rr in range(n) if rr != r])

    def rec(dom):
        # Propagate singletons (including ones created by elimination).
        dom = dom[:]
        queue = [i for i in range(m) if dom[i] & (dom[i] - 1) == 0]
        done = set()
        while queue:
            cell = queue.pop()
            if cell in done:
                continue
            done.add(cell)
            bit = dom[cell]
            if not bit:
                return None
            for p in peers[cell]:
                if dom[p] & bit:
                    dom[p] &= ~bit
                    if not dom[p]:
                        return None
                    if dom[p] & (dom[p] - 1) == 0:
                        queue.append(p)
        best, best_size = -1, n + 1
        for i in range(m):
            s = dom[i].bit_count()
            if 1 < s < best_size:
                best, best_size = i, s
        if best < 0:
            return dom
        bits = []
        d = dom[best]
        while d:
            bit = d & -d
            bits.append(bit)
            d ^= bit
        rng.shuffle(bits)
        for bit in bits:
            child = dom[:]
            child[best] = bit
            ok = True
            for p in peers[best]:
                if child[p] & bit:
                    child[p] &= ~bit
                    if not child[p]:
                        ok = False
                        break
            if ok:
                got = rec(child)
                if got is not None:
                    return got
        return None

    dom = rec([full] * m)
    return [d.bit_length() for d in dom]


def make_puzzle(n, rng, given_frac, ineq_count, arbitrary=False):
    sol = random_latin(n, rng)
    givens = [v if rng.random() < given_frac else 0 for v in sol]
    pairs = []
    if arbitrary:
        cells = list(range(n * n))
        rng.shuffle(cells)
        pairs = [(cells[i], cells[i + 1]) for i in range(0, len(cells) - 1, 2)]
    else:
        for r in range(n):
            for c in range(n):
                if c + 1 < n:
                    pairs.append((r * n + c, r * n + c + 1))
                if r + 1 < n:
                    pairs.append((r * n + c, (r + 1) * n + c))
    rng.shuffle(pairs)
    pairs = [(a, b) for a, b in pairs if sol[a] != sol[b]]
    edges = []
    for a, b in pairs[:ineq_count]:
        edges.append((a, b) if sol[a] < sol[b] else (b, a))
    return givens, edges


def test_sample():
    sample = ("1\n4 6\n0 0 0 0\n3 0 0 0\n4 0 0 0\n0 0 0 0\n"
              "0 0 0 1\n0 1 0 2\n0 2 0 3\n1 2 1 3\n2 3 2 2\n3 1 3 0\n")
    expected = "1 2 3 4\n3 4 1 2\n4 3 2 1\n2 1 4 3\n"
    got = render(parse_puzzles(sample.encode()))
    assert got == expected, f"sample mismatch:\n{got}"
    # Also through the CLI / stdin path, exactly like the brief's checker.
    proc = subprocess.run([sys.executable, str(HERE / "main.py")],
                          input=sample, capture_output=True, text=True,
                          timeout=30)
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout == expected, proc.stdout
    print("sample: OK")


def test_bruteforce_4x4(rng, trials=300):
    sols = []
    for rows in permutations(permutations(range(1, 5)), 4):
        flat = [v for row in rows for v in row]
        if all({flat[r * 4 + c] for r in range(4)} == {1, 2, 3, 4}
               for c in range(4)):
            sols.append(flat)
    for _ in range(trials):
        givens = [rng.choice([0, 0, 0, 1, 2, 3, 4]) for _ in range(16)]
        edges = []
        for _ in range(rng.randrange(0, 9)):
            a, b = rng.sample(range(16), 2)
            edges.append((a, b))
        brute = [s for s in sols
                 if all(g == 0 or g == s[i] for i, g in enumerate(givens))
                 and all(s[a] < s[b] for a, b in edges)]
        got = solve_one(4, givens, edges)
        if not brute:
            assert got is None, f"expected unsat, got {got}"
        else:
            check_solution(4, givens, edges, got)
    print(f"brute-force 4x4 cross-check ({trials} random, incl. unsat): OK")


def test_random(rng):
    cases = [
        # (n, trials, given_frac, inequalities)
        (4, 60, 0.15, 6),
        (5, 60, 0.20, 10),
        (6, 60, 0.20, 14),
        (7, 40, 0.18, 20),
        (8, 40, 0.15, 28),
        (8, 20, 0.05, 40),   # sparse givens, inequality-heavy
        (9, 10, 0.15, 36),   # beyond bounty range, sanity only
    ]
    for n, trials, frac, k in cases:
        start = time.perf_counter()
        worst = 0.0
        for _ in range(trials):
            givens, edges = make_puzzle(n, rng, frac, k,
                                        arbitrary=(rng.random() < 0.3))
            t0 = time.perf_counter()
            sol = solve_one(n, givens, edges)
            worst = max(worst, time.perf_counter() - t0)
            check_solution(n, givens, edges, sol)
        total = time.perf_counter() - start
        print(f"random {n}x{n}: {trials} puzzles OK, "
              f"total {total:.3f}s (incl. generation), worst solve {worst*1000:.1f}ms")


def test_batch_timing(rng):
    """Worst bounty shape: T=32, mixed N=4..8, sparse clues."""
    puzzles = []
    for i in range(32):
        n = 4 + (i % 5)
        givens, edges = make_puzzle(n, rng, 0.12, 4 * n)
        puzzles.append((n, givens, edges))
    start = time.perf_counter()
    for n, givens, edges in puzzles:
        check_solution(n, givens, edges, solve_one(n, givens, edges))
    elapsed = time.perf_counter() - start
    print(f"batch T=32 mixed N=4..8 sparse: {elapsed:.3f}s total solve time")


def main():
    rng = random.Random(20261217)
    test_sample()
    test_bruteforce_4x4(rng)
    test_random(rng)
    test_batch_timing(rng)
    print("ALL TESTS PASSED")


if __name__ == "__main__":
    main()
