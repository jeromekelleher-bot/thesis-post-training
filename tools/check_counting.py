"""Compare Lean's executable counter and buffer interpreter with all binary cut patterns."""
import json
import subprocess
from validate_datasets import LEAN, ROOT


def compositions(n):
    for mask in range(1 << (n - 1)):
        cuts = [0, *(i for i in range(1, n) if mask & (1 << (i - 1))), n]
        yield [b - a for a, b in zip(cuts, cuts[1:])]


def main():
    restrictions = {"all": lambda x: 1, "ascending": lambda x: x,
                    "distinct": lambda x: x + 1, "alladi": lambda x: x + 6 + (x % 2 == 0),
                    "gap": lambda x: 10 if x == 1 else 1}
    raw = subprocess.check_output(["lake", "env", "lean", "--run", ROOT / "tools/CountingChecks.lean"],
                                  cwd=LEAN, text=True)
    cases = set()
    matched_visits = 0
    for line in raw.splitlines():
        name, n, m, count, visits = json.loads(line)
        key = (name, n, m)
        assert key not in cases
        cases.add(key)
        sigma = restrictions[name]
        rows = sorted(l for l in compositions(n)
                      if m <= l[0] and all(sigma(x) <= y for x, y in zip(l, l[1:])))
        assert len(rows) == count, (key, rows, count)
        if name != "gap" and m <= n:
            assert rows == visits, (key, rows, visits)
            matched_visits += 1
        if key == ("gap", 3, 1):
            assert rows == [[2, 1], [3]] and visits == [[3]]
    assert cases == {(name, n, m) for name in restrictions for n in range(1, 12)
                     for m in range(1, n+2)}
    print(f"{len(cases)} counts and {matched_visits} ordered visit lists matched; "
          "nonmonotone counterexample reproduced")


if __name__ == "__main__":
    main()
