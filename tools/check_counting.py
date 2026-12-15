"""Compare Lean's executable counter and buffer interpreter with all binary cut patterns."""
import json
import subprocess
from pilot_snapshot import LEAN, check


def compositions(n):
    for mask in range(1 << (n - 1)):
        cuts = [0, *(i for i in range(1, n) if mask & (1 << (i - 1))), n]
        yield [b - a for a, b in zip(cuts, cuts[1:])]


def main():
    restrictions = {"all": lambda x: 1, "ascending": lambda x: x,
                    "distinct": lambda x: x + 1, "alladi": lambda x: x + 6 + (x % 2 == 0),
                    "gap": lambda x: 10 if x == 1 else 1}
    raw = subprocess.check_output(["lake", "env", "lean", "--run", "CheckCounting.lean"],
                                  cwd=LEAN, text=True)
    cases = set()
    matched_visits = 0
    for line in raw.splitlines():
        name, n, m, count, visits = json.loads(line)
        key = (name, n, m)
        check(key not in cases, f"duplicate input {key}")
        cases.add(key)
        sigma = restrictions[name]
        rows = sorted(l for l in compositions(n)
                      if m <= l[0] and all(sigma(x) <= y for x, y in zip(l, l[1:])))
        check(len(rows) == count, f"count mismatch at {key}")
        if name != "gap" and m <= n:
            check(rows == visits, f"visit mismatch at {key}")
            matched_visits += 1
        if key == ("gap", 3, 1):
            check(rows == [[2, 1], [3]] and visits == [[3]], "nonmonotone witness changed")
    # 77 (n, m) pairs per restriction; each row examines all 2^(n-1) cut patterns.
    expected = {(name, n, m) for name in restrictions for n in range(1, 12)
                for m in range(1, n+2)}
    check(cases == expected, "case coverage mismatch")
    print(f"{len(cases)} counts and {matched_visits} ordered visit lists matched; "
          "nonmonotone counterexample reproduced")


if __name__ == "__main__":
    main()
