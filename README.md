![make.fun](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989.svg) ![rank](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/sence06/makefun-futoshiki-solver/rank.svg) ![reward](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/sence06/makefun-futoshiki-solver/reward.svg)

Entry for [make.fun](https://make.fun/bounty/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989).

# Futoshiki Blitz Solver

A fast Python solver for the make.fun bounty
**"Futoshiki Blitz: Fastest Inequality Grid Solver"**
(https://make.fun/bounty/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989).

## Input / output format (from the bounty brief)

Input:

```
T
For each puzzle:
  N K
  N lines of N integers   (0 = empty, 1..N = given)
  K lines: r1 c1 r2 c2    (0-indexed; grid[r1][c1] < grid[r2][c2])
```

with `1 <= T <= 32` and `4 <= N <= 8`. Every puzzle has a unique solution;
each row and column must contain `1..N` exactly once.

Output: for each puzzle, `N` lines of space-separated integers
(no blank line between puzzles).

## Usage

```bash
# stdin -> stdout (as in the brief's sample checker)
python3 main.py < sample.txt

# explicit files
python3 main.py input.txt output.txt

# batch mode: reads /input/<id>.in, writes /output/<id>.out
python3 main.py
```

Requires Python 3.10+ (developed against the bounty's Python 3.13 target;
no third-party dependencies).

## Algorithm

Bitmask domains (bit `v-1` set <=> value `v` still possible) with:

- inequality-chain bound tightening (longest paths in the `<` DAG),
- arc consistency on every inequality edge,
- singleton elimination across row/column peers,
- hidden singles in dirty rows/columns only (light propagation, tried first),
- hidden pairs and naked pairs/triples (strong propagation, used on restart
  if light search exceeds a node budget),
- MRV branching with an inequality-degree tie-break and
  least-constraining value ordering.

## Tests

```bash
python3 test_solver.py
```

Covers the official sample, a brute-force cross-check on 300 random 4x4
puzzles (including unsatisfiable ones), randomised validity checks for
4x4-9x9, and a worst-shape batch timing (T=32, mixed N=4..8, sparse clues).

## License

MIT — see `LICENSE`.
