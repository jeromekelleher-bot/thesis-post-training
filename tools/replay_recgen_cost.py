"""Replay RecGen's cost proofs, compiler submissions and independent first attempt."""
import argparse
import json
import subprocess
from pathlib import Path

from counting_attempt import snapshots
from pilot_snapshot import LEAN, ROOT, build_package, check, sha
from replay_counting import replay, tasks
from validate_datasets import check_proof, classify, pinned_environment, records

DATA = ROOT / "datasets/recgen-cost"
LEDGER = DATA / "evidence/compiler.jsonl"
FAMILY = "the-rec-gen-cat"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true", help="regenerate the historical proof records")
    parser.add_argument("--check-current", action="store_true", help="check the reviewed sources and audit the current cost module")
    args = parser.parse_args()
    inv = json.loads((ROOT / "inventory/recgen-cost.json").read_text())
    edits = list(snapshots(records(LEDGER)))
    file = "lean/" + inv["targets"][FAMILY]["file"]
    check(all("lean/" + r["file"] == file for r, _ in edits), "unexpected compiler input")
    final, module = edits[-1]
    check(final["exit_code"] == 0, "unverified final submission")
    frozen = {file: module}
    for path, digest in inv["files"].items():
        if args.check_current:
            reviewed = inv["author_review"]["module_sha256"] if path == file else digest
            check(sha((ROOT / path).read_text()) == reviewed, f"current source mismatch: {path}")
        if path not in frozen:
            current = ROOT / path
            if current.is_file() and sha(current.read_text()) == digest:
                frozen[path] = current.read_text()
            else:
                revision = inv["source_revision"] if path.startswith("thesis/") else inv["pre_edit_revision"]
                frozen[path] = subprocess.check_output(["git", "show", f"{revision}:{path}"], cwd=ROOT, text=True)
        check(sha(frozen[path]) == digest, f"historical source mismatch: {path}")

    inventory = json.loads((ROOT / "inventory/chapters.json").read_text())
    check(inventory["source_revision"] == inv["source_revision"], "thesis revision mismatch")
    pairs = list(tasks(inv, {r["id"]: r for r in inventory["items"]}, frozen))
    path = DATA / "tasks.jsonl"
    output = "".join(json.dumps(task, ensure_ascii=False) + "\n" for _, task in pairs)
    if args.export:
        path.write_text(output)
        return
    check(path.read_text() == output, "historical proof records differ")
    call, = records(DATA / "evidence/authoring.jsonl")
    attempt = inv["fresh_attempt"]
    check(call["target"] == attempt["target"] and call["tools"] == [] and not call["provider_error"]
          and call["model"] in call["usage"] and sha(call["prompt"]) == attempt["prompt_sha256"],
          "fresh attempt metadata mismatch")
    prefix, task = next(p for p in pairs if p[1]["id"] == FAMILY + "/" + call["target"])
    prompt = call["prompt"].split("\n\n", 1)[1]
    base = prefix + task["statement"]
    check(prompt == base + "\n :=\n", "fresh prompt has a different Lean context")
    check(edits[0][1] == base + " := " + call["proposal"] + "\n\nend Thesis.RecGen\n",
          "first compiler submission differs from the proposal")

    # Build only the imports. The cost module itself is absent from the prover's library.
    imports = {Path(p).relative_to("lean"): s for p, s in frozen.items() if p.startswith("lean/") and p != file}
    with pinned_environment(build_package(imports, ["Thesis.Algorithms.RecGen", "Thesis.IRC.Counting"])):
        accepted, diagnostic = classify(prompt, call["proposal"], task["declaration"])
        check(accepted == attempt["accepted"], diagnostic or "fresh classification changed")
        print(f"Fresh tool-free {call['target']}: {'accepted' if accepted else 'rejected'}", flush=True)
        replay(pairs, len(inv["targets"]), LEDGER)
        if args.check_current:
            names = [task["declaration"] for _, task in pairs]
            check_proof((ROOT / file).read_text(), *names, "Thesis.RecGen.invocation_cost",
                        "Thesis.RecGen.work_exact")
            print("Reviewed invocation count and weighted cost proofs audited.")


if __name__ == "__main__":
    main()
