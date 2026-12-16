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
        differences = successors = 0
        for n in range(1, 13):
            valid = sorted(p for p in compositions(n) if all(sigma(x) <= y for x, y in zip(p, p[1:])))
            for m in range(1, n + 1):
                parts = [p for p in valid if p[0] >= m]
                case = next(results, None)
                check(case and case[:3] == [name, n, m], f"missing case {(name, n, m)}")
                for p, q, row in zip(parts, parts[1:] + [None], case[3], strict=True):
                    actual, successor, greedy = row
                    check((actual, successor) == (p, q), f"successor mismatch at {(name, n, m, p)}")
                    check((greedy is None) == (q is None), f"greedy terminal mismatch at {(name, n, m, p)}")
                    differences += greedy != q
                successors += len(parts) - 1
                sets += 1
        check(differences == (429 if name == "gapAtTwo" else 0), f"unexpected greedy differences for {name}")
        print(f"{name}: greedy suffix differs for {differences} of {successors} immediate successors")
        comparisons += successors
    check(next(results, None) is None, "unexpected extra cases")
    print(f"{comparisons} immediate successors and {sets} terminal singletons matched cut enumeration")


if __name__ == "__main__":
    main()
