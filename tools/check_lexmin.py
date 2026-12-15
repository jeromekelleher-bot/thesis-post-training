"""Check the listing against cut patterns and the thesis's worked examples."""
import json
import subprocess

from check_counting import compositions
from pilot_snapshot import LEAN, check


def listing(sigma, n, m):
    a = [0] * n
    k, x, y = 0, m, n - m
    while sigma(x) <= y:
        a[k] = x
        x = sigma(x)
        y -= x
        k += 1
    a[k] = x + y
    return a[:k + 1]


def main():
    restrictions = {"all": lambda x: 1, "ascending": lambda x: x, "distinct": lambda x: x + 1,
                    "distance2": lambda x: x + 2, "alladi": lambda x: x + 6 + (x % 2 == 0),
                    "bump": lambda x: x + 1 + 10 * (x in (3, 4))}
    expected = {(name, n, m) for name in restrictions for n in range(1, 26) for m in range(1, n + 1)}
    minima = {}
    for n in range(1, 14):
        for name, sigma in restrictions.items():
            valid = [row for row in compositions(n) if all(sigma(x) <= y for x, y in zip(row, row[1:]))]
            for m in range(1, n + 1):
                minima[name, n, m] = min(row for row in valid if row[0] >= m)
    lines = subprocess.check_output(["lake", "env", "lean", "--run", "CheckLexMin.lean"],
                                    cwd=LEAN, text=True).splitlines()
    bump_mismatches = set()
    for line in lines:
        name, n, m, recurrence, result, reference = json.loads(line)
        key = name, n, m
        check(key in expected, f"duplicate or unexpected input {key}")
        expected.remove(key)
        check(result == recurrence == listing(restrictions[name], n, m), f"listing mismatch at {key}")
        if n <= 13:
            check(reference == minima[key], f"reference minimum mismatch at {key}")
            if name != "bump":
                check(result == reference, f"greedy minimum mismatch at {key}")
            elif result != reference:
                bump_mismatches.add((n, m))
        if key == ("bump", 13, 3):
            check(result == [13] and minima[key] == [5, 8], "thesis nonmonotone example")
        if key == ("distinct", 10, 2):
            check(result == [2, 3, 5], "thesis minimum example")
        if key == ("distinct", 5, 2):
            check(result == [2, 3], "guard equality must continue")
    check(bump_mismatches == {(11, 3), (11, 4), (12, 3), (12, 4), (13, 2), (13, 3), (13, 4)},
          f"unexpected nonmonotone disagreements: {sorted(bump_mismatches)}")
    check(not expected, f"missing inputs {expected}")
    print(f"{len(lines)} listing runs matched; 546 minima checked by cut patterns; all seven bump disagreements reproduced")


if __name__ == "__main__":
    main()
