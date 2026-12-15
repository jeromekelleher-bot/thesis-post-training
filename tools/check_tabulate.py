"""Compare Tabulate with cut patterns and a sum over feasible first parts."""
import json
import subprocess
from functools import cache

from check_counting import compositions
from pilot_snapshot import LEAN, check


def first_part_counts(sigma):
    @cache
    def count(n, m):
        if m > n:
            return 0
        return 1 + sum(count(n - x, sigma(x)) for x in range(m, n) if x + sigma(x) <= n)
    return count


def main():
    cases = {"all": lambda x: 1, "ascending": lambda x: x, "distinct": lambda x: x + 1,
             "distance2": lambda x: x + 2, "alladi": lambda x: x + 6 + (x % 2 == 0),
             "gap": lambda x: 10 if x == 1 else 1}
    expected = {(name, limit) for name in cases for limit in (0, 1, 12, 50)}
    sums = {name: first_part_counts(sigma) for name, sigma in cases.items()}
    raw = subprocess.check_output(["lake", "env", "lean", "--run", "CheckTabulate.lean"],
                                  cwd=LEAN, text=True)
    for line in raw.splitlines():
        name, limit, sizes, cells, outside = json.loads(line)
        key = name, limit
        check(key in expected, f"unexpected or duplicate table {key}")
        expected.remove(key)
        check(sizes == list(range(1, limit + 1)) and len(cells) == limit, f"wrong shape {key}")
        check(outside == [None] * 4, f"out-of-domain lookup succeeded {key}")
        for n, row in enumerate(cells, 1):
            check(row == [sums[name](n, m) for m in range(1, n + 1)], f"first-part sum {key}, n={n}")
            if limit == 12:
                starts = [parts[0] for parts in compositions(n)
                          if all(cases[name](x) <= y for x, y in zip(parts, parts[1:]))]
                check(row == [sum(x >= m for x in starts) for m in range(1, n + 1)],
                      f"cut patterns {key}, n={n}")
        if key == ("distance2", 50):
            # The thesis prints C(n,2) through n=20. Its first zero is above the triangle.
            check([0] + [row[1] for row in cells[1:20]] ==
                  [0,1,1,1,1,2,2,3,3,4,4,6,6,8,9,11,12,15,16,20], "thesis sequence")
    check(not expected, f"missing tables {expected}")
    print("24 tables matched first-part sums through N=50, cut patterns through n=12, and the printed sequence")


if __name__ == "__main__":
    main()
