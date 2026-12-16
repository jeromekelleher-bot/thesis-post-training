"""Export or verify the Chapter 3 and RecGen records against the pinned implementation."""
import argparse
import json
import os
import re
import subprocess
from pathlib import Path

from counting_attempt import LEDGER, snapshots
from pilot_baseline import verify_baseline
from pilot_snapshot import INVENTORY, build_package, git_file
from validate_datasets import pinned_environment, LEAN, ROOT, check, check_proof, elaborate, records, sha

DATA = ROOT / "datasets/counting"


def tasks(inv, items, frozen):
    roles = {name: role for role, names in inv["task_roles"].items() for name in names}
    for family, target in inv["targets"].items():
        origin = items[family]
        text = frozen[origin["file"]].splitlines()
        files = dict.fromkeys(target["declarations"], target["file"])
        files.update(target.get("supporting_tasks", {}))
        for name, file in files.items():
            lo, hi = target.get("source_lines", {}).get(name, origin["lines"])
            check(1 <= lo <= hi <= len(text), f"invalid source span for {name}")
            path = LEAN / file
            src = frozen[str(path.relative_to(ROOT))]
            namespace = re.search(r"^namespace ([\w.]+)$", src, re.M)[1]
            start = re.search(rf"^(?:def|theorem) {name} ", src, re.M).start()
            sep = src.index(" :=", start)
            # Include recursive termination proofs, which are flush left.
            stop = re.search(r"\n(?=(?:/--|theorem |def |end ))", src[sep:]).start() + sep
            prefix = src[:start]
            yield prefix, dict(
                id=family + "/" + name, family=family, split=inv["split"],
                source_revision=inv["source_revision"], formal_revision=inv["formal_revision"],
                source=dict(path=origin["file"], lines=[lo, hi], text="\n".join(text[lo-1:hi])),
                reading=target["reading"],
                declaration=namespace + "." + name, proof_role=roles[name],
                context=dict(path=str(path.relative_to(ROOT)), lines=prefix.count("\n"), sha256=sha(prefix)),
                statement=src[start:sep], completion=src[sep+3:stop].rstrip())


def verify_attempts():
    sources = {}
    first = {}
    for row, code in snapshots(records(LEDGER)):
        sources[row["file"]] = (row, code)
        first.setdefault(Path(row["file"]).stem.lower(), code)
    proposals = records(DATA / "evidence/authoring.jsonl")
    check(len(first) == len(proposals) == 4, "missing model or compiler evidence")
    for call in proposals:
        check(call["proposal"] + "\n" == first[call["target"]], "first edit differs from proposal")
    for name, (row, _) in sources.items():
        check(not row["exit_code"], f"unverified final edit: {name}")
    return {"lean/" + name: code for name, (_, code) in sources.items()}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--check-current", action="store_true", help="compare current definitions and statements with the recorded baseline")
    mode.add_argument("--export", action="store_true", help="write the records instead of replaying them")
    args = p.parse_args()
    inv = json.loads((ROOT / "inventory/counting.json").read_text())
    if args.check_current:
        verify_baseline(inv)
        modules = ["Thesis.IRC.Counting", "Thesis.Algorithms.RecGen"]
        subprocess.run(["lake", "build", *modules], cwd=LEAN, check=True)
        os.environ["LEAN_PATH"] = subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], cwd=LEAN, text=True).strip()
        evidence = [name for target in inv["targets"].values() for name in target.get("current_evidence", [])]
        check_proof("".join(f"import {module}\n" for module in modules), *evidence)
        print(f"Current definition and statement baseline matched; {len(evidence)} review declarations audited.")
        return
    frozen = verify_attempts()
    pilot = json.loads(INVENTORY.read_text())
    for name, digest in inv["files"].items():
        if name not in frozen:
            if pilot["historical_files"].get(name) == digest:
                rev = pilot["formal_revision"] if name.startswith("lean/") else pilot["source_revision"]
                frozen[name] = git_file(rev, name)
            else:
                current = (ROOT / name).read_text()
                if sha(current) == digest:
                    frozen[name] = current
                else:
                    frozen[name] = subprocess.check_output(
                        ["git", "show", inv["formal_revision"] + ":" + name], cwd=ROOT, text=True)
        check(sha(frozen[name]) == digest, "historical source mismatch: " + name)
    inventory = json.loads((ROOT / "inventory/chapters.json").read_text())
    check(inventory["source_revision"] == inv["source_revision"], "source revision mismatch")
    items = {row["id"]: row for row in inventory["items"]}
    pairs = list(tasks(inv, items, frozen))
    output = "".join(json.dumps(task, ensure_ascii=False) + "\n" for _, task in pairs)
    path = DATA / "tasks.jsonl"
    if args.export:
        path.write_text(output)
        return
    check(output == path.read_text(), "records differ from pinned targets")
    sources = {Path(name).relative_to("lean"): code for name, code in frozen.items() if name.startswith("lean/")}
    targets = ["Thesis.IRC.Counting", "Thesis.Algorithms.RecGen"]
    with pinned_environment(build_package(sources, targets)):
        replay(pairs, len(inv["targets"]))


def replay(pairs, families, ledger=LEDGER):
    rejected = 0
    for row, code in snapshots(records(ledger)):
        # Cache misses describe the historical installation. They can disappear on a full build.
        if row["exit_code"] and "error: object file" not in row["diagnostics"]:
            attempt = elaborate(code)
            check(attempt.returncode != 0 and row["diagnostics"].splitlines()[0] in attempt.stdout,
                  "failed edit did not reproduce: " + row["file"])
            rejected += 1
    print(f"{rejected} historical compiler rejections reproduced")
    for prefix, task in pairs:
        check_proof(prefix + task["statement"] + " :=" + task["completion"], task["declaration"])
    print(f"{len(pairs)} isolated completions replayed and audited across {families} source results")


if __name__ == "__main__":
    main()
