"""Compare each reference successor with adjacent entries in an independent cut enumeration."""
import json
import subprocess

from check_counting import compositions
from pilot_snapshot import LEAN, check


def main():
    run = subprocess.run(["lake", "env", "lean", "--run", "CheckLexSucc.lean"],
                         cwd=LEAN, text=True, capture_output=True)
    check(run.returncode == 0, run.stderr + run.stdout[-2000:])
    results = iter(map(json.loads, run.stdout.splitlines()))
    comparisons = sets = 0
    restrictions = [("all", lambda x: 1), ("ascending", lambda x: x),
                    ("distinct", lambda x: x + 1), ("gapAtTwo", lambda x: 10 if x == 2 else 1)]
    for name, sigma in restrictions:
        for n in range(1, 13):
            valid = sorted(p for p in compositions(n) if all(sigma(x) <= y for x, y in zip(p, p[1:])))
            for m in range(1, n + 1):
                parts = [p for p in valid if p[0] >= m]
                expected = [[p, q] for p, q in zip(parts, parts[1:] + [None], strict=True)]
                check(next(results, None) == [name, n, m, expected], f"successor mismatch at {(name, n, m)}")
                comparisons += len(parts) - 1
                sets += 1
    check(next(results, None) is None, "unexpected extra cases")
    print(f"{comparisons} immediate successors and {sets} terminal singletons matched cut enumeration")


if __name__ == "__main__":
    main()
