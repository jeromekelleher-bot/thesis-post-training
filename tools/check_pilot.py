"""Independent finite oracles for the pilot. Run from any working directory."""
import json
import re
import subprocess
from functools import cache
from pathlib import Path
from pilot_snapshot import check

ROOT = Path(__file__).resolve().parents[1]


@cache
def partitions(total, minimum=1):
    if total == 0:
        return ((),)
    return tuple(
        (x, *rest)
        for x in range(minimum, total + 1)
        for rest in partitions(total - x, x)
    )


def distinct_odd_counts(limit):
    # Choose each odd integer zero or one times.
    counts = [1] + [0] * limit
    for odd in range(1, limit + 1, 2):
        for n in range(limit, odd - 1, -1):
            counts[n] += counts[n - odd]
    return counts


def gap(x):
    return x + 6 + (x % 2 == 0)


def trace_writes_at_twelve():
    tape = ROOT / "thesis/graphics/algorithm-traces/rule-asc-w.tex"
    return [(int(i), -int(v)) for i, v in re.findall(
        r"\\put\((\d+),(-?\d+)\)\{\\circle\*\{0\.5\}\}", tape.read_text()
    )]


def listing(n):
    """Literal zero-based transcription, recording (array index, visits so far)."""
    a = [0] * max(n, 2)
    a[:2] = [0, n]
    writes = [(0, 0), (1, 0)]
    log = [[2, 0, 0], [3, 1, n]]
    visits = []
    k = 1
    while k:
        log.extend([[5, k, a[k]], [6]])
        y = a[k] - 1
        k -= 1
        log.append([7, k, a[k]])
        x = a[k] + 1
        while x <= y:
            a[k] = x
            log.extend([[9, k, x], [11]])
            writes.append((k, len(visits)))
            y -= x
            k += 1
        a[k] = x + y
        log.extend([[13, k, a[k]], [14]])
        writes.append((k, len(visits)))
        visits.append(tuple(a[:k + 1]))
    return visits, writes, log


def main():
    odd = distinct_odd_counts(25)
    result = subprocess.run(["lake", "env", "lean", "--run", "CheckPilot.lean"],
                            cwd=ROOT / "lean", text=True, capture_output=True, check=True)
    actual = [json.loads(line) for line in result.stdout.splitlines()]
    check([row["n"] for row in actual] == list(range(1, 26)), "expected all totals from 1 through 25")
    for row in actual:
        n = row["n"]
        if n <= 10:
            check(row["without_two"] == odd[n], f"Lean Alladi count at {n}")
        expected = partitions(n)
        rows = [p for p in expected if all(gap(x) <= y for x, y in zip(p, p[1:]))]
        c1, c2, c3 = (sum(p[0] >= m for p in rows) for m in (1, 2, 3))
        check(c1 - c2 + c3 == sum(2 not in p for p in rows) == odd[n], f"Alladi repair at {n}")
        if n == 1:
            check(c2 - c1 + c3 == -1, "printed Alladi counterexample")
        visits, writes, log = listing(n)
        check(log == row["instructions"], f"instruction or array access mismatch at {n}")
        check(tuple(visits) == expected == tuple(map(tuple, row["visits"])), f"visit sequence at {n}")
        check(writes == list(map(tuple, row["writes"])), f"write marks at {n}")
        check(len(writes) - 2 == 2 * len(expected) - 1, f"charged writes at {n}")
        if n == 12:
            check(writes == trace_writes_at_twelve() and len(writes) == 155, "archived write tape")
    print("Verified both independent counts and RuleAsc visits at n=1..25; all 155 tape marks match.")


if __name__ == "__main__":
    main()
