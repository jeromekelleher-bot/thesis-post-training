"""Compare complete Lean event traces to the thesis while-loop listing."""
import json
import subprocess

from pilot_snapshot import LEAN, check


def listing(sigma, n, m):
    buffer = [0] * n
    log = []

    def recgen(total, minimum, k):
        log.append("enter")
        x = minimum
        while x + sigma(x) <= total:
            log.append("passed")
            buffer[k] = x
            recgen(total - x, sigma(x), k + 1)
            x += 1
        log.append("failed")
        buffer[k] = total
        log.append(buffer[:k + 1])

    recgen(n, m, 0)
    return log


def main():
    cases = {"unrestricted": (lambda x: 1, 11), "ascending": (lambda x: x, 25),
             "distinct": (lambda x: x + 1, 25),
             "alladi": (lambda x: x + 6 + (x % 2 == 0), 25),
             "gap": (lambda x: 10 if x == 1 else 1, 25)}
    expected = {(name, n, m) for name, (_, limit) in cases.items()
                for n in range(1, limit + 1) for m in range(1, n + 1)}
    result = subprocess.check_output(["lake", "env", "lean", "--run", "CheckRecGenCost.lean"],
                                     cwd=LEAN, text=True)
    for line in result.splitlines():
        name, n, m, count, log = json.loads(line)
        key = (name, n, m)
        check(key in expected, f"duplicate or unexpected input {key}")
        expected.remove(key)
        check(log == listing(cases[name][0], n, m), f"event mismatch at {key}")
        visits = sum(isinstance(e, list) for e in log)
        check(log.count("enter") == log.count("failed") == visits
              and log.count("passed") == visits - 1, f"event count mismatch at {key}")
        if name != "gap":
            check(visits == count, f"composition count mismatch at {key}")
        elif (n, m) == (12, 1):
            check((visits, count) == (13, 146), f"nonmonotone witness changed at {key}")
    check(not expected, "missing inputs")
    print(f"{len(result.splitlines())} complete event traces and counts matched the listing")


if __name__ == "__main__":
    main()
