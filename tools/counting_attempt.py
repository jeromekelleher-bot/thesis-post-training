"""Record a compiler attempt for this batch, including failed edits and the measured process time."""
import argparse
import hashlib
import json
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path

from validate_datasets import LEAN, ROOT

LEDGER = ROOT / "datasets/counting/evidence/compiler.jsonl"


def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()


def snapshots(records):
    current = {}
    for r in records:
        old = current.get(r["file"], "")
        change = r["edit"]
        if digest(old) != r["before"]:
            raise ValueError("pre-edit snapshot mismatch")
        i = change["offset"]
        current[r["file"]] = old[:i] + change["insert"] + old[i + change["remove"]:]
        if digest(current[r["file"]]) != r["after"]:
            raise ValueError("post-edit snapshot mismatch")
        yield r, current[r["file"]]


def splice(old, new):
    start = next((i for i, (a, b) in enumerate(zip(old, new)) if a != b), min(len(old), len(new)))
    end = 0
    while end < min(len(old), len(new)) - start and old[-end-1] == new[-end-1]:
        end += 1
    return {"offset": start, "remove": len(old)-start-end, "insert": new[start:len(new)-end]}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", help="module path relative to lean/")
    p.add_argument("--ledger", type=Path, default=LEDGER)
    args = p.parse_args()
    source = (LEAN / args.file).read_text()
    old = ""
    for r, s in snapshots(map(json.loads, args.ledger.read_text().splitlines()) if args.ledger.exists() else []):
        if r["file"] == args.file:
            old = s
    started = time.monotonic()
    timestamp = datetime.now(timezone.utc).isoformat(timespec="seconds")
    result = subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                             "--stdin"], input=source, text=True, cwd=LEAN, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    output = result.stdout.replace(str(ROOT), "<repo>")
    row = dict(file=args.file, utc=timestamp, elapsed_s=round(time.monotonic()-started, 3),
               before=digest(old), after=digest(source), edit=splice(old, source),
               exit_code=result.returncode, diagnostics=output)
    with args.ledger.open("a") as f:
        f.write(json.dumps(row, ensure_ascii=False) + "\n")
    print(output, end="")
    raise SystemExit(result.returncode)


if __name__ == "__main__":
    main()
