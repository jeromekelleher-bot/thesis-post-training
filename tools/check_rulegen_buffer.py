"""Compare every buffer transition with independently enumerated admissible compositions."""
import json
import subprocess

from pilot_snapshot import LEAN, check


def compositions(total, lower, sigma):
    for first in range(lower, total):
        for tail in compositions(total - first, sigma(first), sigma):
            yield [first, *tail]
    if lower <= total:
        yield [total]


def main():
    result = subprocess.run(["lake", "env", "lean", "--run", "CheckRuleGenBuffer.lean"],
                            cwd=LEAN, text=True, capture_output=True, timeout=120)
    check(result.returncode == 0, result.stdout[-2000:] + result.stderr)
    rows = iter(map(json.loads, result.stdout.splitlines()))
    visits = shorter = cases = 0
    for name, sigma, limit in [("all", lambda _: 1, 10), ("ascending", lambda x: x, 25),
                               ("distinct", lambda x: x + 1, 25)]:
        for n in range(1, limit + 1):
            for m in range(1, n + 1):
                cases += 1
                previous = [m - 1, n - m + 1] + [n + 1] * (n - 2)
                live = 2
                for parts in compositions(n, m, sigma):
                    expected = parts + previous[len(parts):]
                    row = next(rows, None)
                    check(row == [name, n, m, len(parts), expected],
                          f"buffer mismatch at {(name, n, m, parts)}: {row}")
                    shorter += len(parts) < live
                    visits += 1
                    previous, live = expected, len(parts)
    check(next(rows, None) is None, "unexpected trailing visits")
    print(f"{cases} complete RuleGen traces matched enumeration, with {visits} fixed-buffer visits "
          f"including {shorter} shorter outputs")


if __name__ == "__main__":
    main()
