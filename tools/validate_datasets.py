"""Replay the pilot from pinned pre-declaration contexts. Uses only Python's stdlib."""
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def git_file(revision, path):
    proc = subprocess.run(["git", "show", f"{revision}:{path}"], cwd=ROOT,
                          text=True, capture_output=True)
    if proc.returncode == 0:
        return proc.stdout
    # A squash merge or shallow checkout can lack the pilot commit. Only accept an
    # identical file in this case; the recorded digest identifies its exact bytes.
    inventory = json.loads((ROOT / "inventory/results.yaml").read_text())
    source = (ROOT / path).read_text()
    hashes = inventory["definition_files"] | inventory["snapshot_files"]
    check(revision in (inventory["formal_revision"], inventory["source_revision"])
          and sha(source) == hashes[path], f"missing pinned snapshot: {revision}:{path}")
    return source


def check(condition, message):
    if not condition:
        raise ValueError(message)


def context(record, revision):
    ref = record["context"]
    source = git_file(revision, ref["path"])
    check(source == (ROOT / ref["path"]).read_text(), f"modified context source {ref['path']}")
    lines = source.splitlines(keepends=True)
    prefix = "".join(lines[:ref["lines"]])
    check(sha(prefix) == ref["sha256"], "context hash mismatch")
    check(source[len(prefix):].startswith(record["statement"] + " := "), "statement drift")
    return prefix + record["statement"] + " := "


def elaborate(code):
    return subprocess.run(
        ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "--stdin"],
        cwd=LEAN, text=True, input=code, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        timeout=120,
    )


def check_proof(code, *declarations):
    commands = "".join(f"\n#print axioms {decl}\n" for decl in declarations)
    p = elaborate(code + commands)
    check(p.returncode == 0, p.stdout)
    for decl in declarations:
        name = re.escape(decl)
        found = re.search(rf"'{name}' depends on axioms: \[([^\]]*)\]", p.stdout, re.S)
        if found:
            axioms = {a.strip() for a in found.group(1).split(",") if a.strip()}
            check(axioms <= ALLOWED_AXIOMS, f"{decl} used {axioms - ALLOWED_AXIOMS}")
        else:
            check(f"'{decl}' does not depend on any axioms" in p.stdout, p.stdout)
    return p.stdout


def records(path):
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def replay(record, base):
    code = base + record["completion"]
    name = record["declaration"]
    if record["kind"] == "tactic":
        old = "by\n  " + record["tactic"] + "\n"
        check(record["completion"].startswith(old), "tactic does not match proof prefix")
        traced = base + record["completion"].replace(
            old, "by\n  trace_state\n  " + record["tactic"] + "\n  trace_state\n", 1)
        output = check_proof(traced, name).split(f"'{name}'", 1)[0].strip()
        check(output == record["goals_before"] + "\n" + record["goals_after"], "goal trace changed")
    elif record["kind"] == "compiler_repair":
        failed = elaborate(base + record["failed_completion"])
        check(failed.returncode != 0 and record["expected_error"] in failed.stdout,
              f"failed attempt no longer reproduces: {failed.stdout}")
    elif record["kind"] == "critic":
        witness = record["counterexample"]
        check(witness["n"] == 1 and witness["printed_count"] == -1 and witness["actual_count"] == 1,
              "counterexample disagrees with the certified statement")
    elif record["kind"] == "verified_program":
        check_proof("import Thesis.Algorithms.RuleAscCount\n", *record["supporting_declarations"])
    else:
        check(record["kind"] == "proof", "unexpected record kind")
    check_proof(code, name)


def main():
    inv = json.loads((ROOT / "inventory/results.yaml").read_text())  # JSON is a YAML subset.
    revision = inv["formal_revision"]
    check(git_file(revision, "lean/lake-manifest.json") == (LEAN / "lake-manifest.json").read_text(),
          "dependency lock drift")
    check(git_file(revision, "lean/lean-toolchain") == (LEAN / "lean-toolchain").read_text(),
          "toolchain pin drift")
    for path, digest in (inv["definition_files"] | inv["snapshot_files"]).items():
        check(sha((ROOT / path).read_text()) == digest, f"frozen formalization changed: {path}")
    # Ask Lake once for the environment. Each submission still gets a fresh Lean process.
    env = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=LEAN, text=True)
    os.environ["LEAN_PATH"] = env.strip()
    families = {i["id"]: i for i in inv["results"]}
    data = [r for f in sorted((ROOT / "datasets").glob("*/pilot.jsonl")) for r in records(f)]
    check({r["id"] for r in data} == set(inv["record_ids"]) and len(data) == len(inv["record_ids"]),
          "missing or duplicate pilot records")
    by_id = {}
    for r in data:
        family = families[r["family"]]
        check(r["split"] == family["split"] and r["source_revision"] == inv["source_revision"]
              and r["formal_revision"] == revision, "family split or provenance mismatch")
        check(r["reviewed_target"] == family["statement"] and r["declaration"] in family["declarations"],
              "reviewed target mismatch")
        loc = family["source"]
        lines = git_file(inv["source_revision"], loc["path"]).splitlines()
        check(r["informal"] == "\n".join(lines[loc["first_line"]-1:loc["last_line"]]), "source span drift")
        base = context(r, revision)
        replay(r, base)
        by_id[r["id"]] = r
        print(f"PASS {r['id']}", flush=True)
    attempts = records(ROOT / "datasets/evaluation/fresh_attempts.jsonl")
    check(len(attempts) == len(families) == len({by_id[a["record_id"]]["family"] for a in attempts}),
          "expected one fresh attempt per family")
    passed = 0
    for a in attempts:
        r = by_id[a["record_id"]]
        prompt = a["prompt_context"]
        check(sha(prompt) == families[r["family"]]["first_attempt_context_sha256"],
              "historical prompt drift")
        check(prompt.rstrip().endswith(r["statement"] + " :="), "fresh target drift")
        check(a["tools"] == [] and a["model"] == inv["tool_versions"]["fresh_prover_model"],
              "fresh attempt configuration drift")
        candidate = a["prompt_context"] + " " + a["candidate"]
        if a["accepted"]:
            check_proof(candidate, r["declaration"])
            passed += 1
        else:
            compiled = elaborate(candidate)
            check(compiled.returncode != 0 and a["diagnostic"] in compiled.stdout, compiled.stdout)
    print(f"{len(data)} curated records replayed; {passed}/{len(attempts)} fresh proofs accepted.")


if __name__ == "__main__":
    main()
