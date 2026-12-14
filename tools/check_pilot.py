"""Independent finite oracles for the pilot. Run from any working directory."""
import json
import re
import subprocess
from functools import cache
from pathlib import Path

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
    visits = []
    k = 1
    while k:
        y = a[k] - 1
        k -= 1
        x = a[k] + 1
        while x <= y:
            a[k] = x
            writes.append((k, len(visits)))
            y -= x
            k += 1
        a[k] = x + y
        writes.append((k, len(visits)))
        visits.append(tuple(a[:k + 1]))
    return visits, writes


def main():
    odd = distinct_odd_counts(25)
    result = subprocess.run(["lake", "env", "lean", "--run", "CheckPilot.lean"],
                            cwd=ROOT / "lean", text=True, capture_output=True, check=True)
    actual = [json.loads(line) for line in result.stdout.splitlines()]
    assert [row["n"] for row in actual] == list(range(1, 26))
    for row in actual:
        n = row["n"]
        if n <= 10:
            assert row["without_two"] == odd[n]
        expected = partitions(n)
        rows = [p for p in expected if all(gap(x) <= y for x, y in zip(p, p[1:]))]
        c1, c2, c3 = (sum(p[0] >= m for p in rows) for m in (1, 2, 3))
        assert c1 - c2 + c3 == sum(2 not in p for p in rows) == odd[n]
        if n == 1:
            assert c2 - c1 + c3 == -1
        visits, writes = listing(n)
        assert tuple(visits) == expected == tuple(tuple(p) for p in row["visits"])
        assert writes == [tuple(mark) for mark in row["writes"]]
        assert len(writes) - 2 == 2 * len(expected) - 1
        if n == 12:
            assert writes == trace_writes_at_twelve() and len(writes) == 155
    print("Verified both independent counts and RuleAsc visits at n=1..25; all 155 tape marks match.")


if __name__ == "__main__":
    main()
