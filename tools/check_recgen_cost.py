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
             "alladi": (lambda x: x + 6 + (x % 2 == 0), 25)}
    expected = {(name, n, m) for name, (_, limit) in cases.items()
                for n in range(1, limit + 1) for m in range(1, n + 1)}
    result = subprocess.check_output(["lake", "env", "lean", "--run", "CheckRecGenCost.lean"],
                                     cwd=LEAN, text=True)
    for line in result.splitlines():
        name, n, m, count, log = json.loads(line)
        key = (name, n, m)
        expected.remove(key)
        check(log == listing(cases[name][0], n, m), f"event mismatch at {key}")
        check(log.count("enter") == log.count("failed") == count
              and log.count("passed") == count - 1
              and sum(isinstance(e, list) for e in log) == count, f"count mismatch at {key}")
    check(not expected, "missing inputs")
    print(f"{len(result.splitlines())} complete event traces and counts matched the listing")


if __name__ == "__main__":
    main()
