"""Rebuild the curated JSONL from the frozen Lean/source revisions and observed evidence."""
import json
import re

from pilot_snapshot import ROOT, git_file, sha
from pilot_program import program_bundle


def theorem_record(inv, family, identifier, kind, path, declaration):
    source = git_file(inv["formal_revision"], path)
    name = declaration.split(".")[-1]
    begin = source.index("theorem " + name + " ")
    split = source.index(" := by", begin)
    # These are ordinary theorems with indented tactic bodies. Stop at the next
    # top-level declaration, doc comment or namespace end.
    boundary = re.search(r"\n(?=\S)", source[split:])
    stop = split + boundary.start() if boundary is not None else len(source)
    prefix = source[:begin]
    loc = family["source"]
    lines = git_file(inv["source_revision"], loc["path"]).splitlines()
    return dict(id=identifier, kind=kind, family=family["id"], split=family["split"],
                source_revision=inv["source_revision"], formal_revision=inv["formal_revision"],
                informal="\n".join(lines[loc["first_line"] - 1:loc["last_line"]]),
                reviewed_target=family["statement"],
                context=dict(path=path, lines=prefix.count("\n"), sha256=sha(prefix)),
                declaration=declaration, statement=source[begin:split],
                completion=source[split + 4:stop].rstrip(), expected="proved")


def main():
    inv = json.loads((ROOT / "inventory/results.json").read_text())
    observed = json.loads((ROOT / "datasets/evaluation/capture.json").read_text())
    feasibility, alladi, rule = inv["results"]
    f = theorem_record(inv, feasibility, "feasible.proof", "proof",
                       "lean/Thesis/IRC/Basic.lean", feasibility["declarations"][0])
    tactic = dict(f, id="feasible.constructor", kind="tactic", tactic="constructor",
                  goals_before=observed["goals_before"], goals_after=observed["goals_after"])
    repair = dict(f, id="feasible.repair", kind="compiler_repair",
                  expected="reject_before_accept_after", failed_completion=observed["failed_completion"],
                  expected_error=observed["expected_error"])
    a = theorem_record(inv, alladi, "alladi.repair", "proof", "lean/Thesis/IRC/Alladi.lean",
                       alladi["declarations"][0])
    a["alignment"] = ("The source excerpt is the printed, flawed row. The theorem proves the "
                      "corrected expression for the gap-restricted objects excluding part 2. "
                      "The distinct-odd identification was checked independently through n=25.")
    c = theorem_record(inv, alladi, "alladi.witness", "critic", "lean/Thesis/IRC/Alladi.lean",
                       alladi["declarations"][1])
    c.update(counterexample=dict(n=1, printed_count=-1, actual_count=1), repair_id=a["id"])
    p = theorem_record(inv, rule, "ruleasc.program", "verified_program",
                       "lean/Thesis/Algorithms/RuleAscCount.lean", rule["declarations"][-1])
    p.update(specification=rule["statement"], implementation="lean/Thesis/Algorithms/RuleAsc.lean",
             entry="Thesis.RuleAsc.run", cost_source=rule["cost_source"],
             supporting_declarations=rule["declarations"][:-1])
    p.update(program_bundle(inv))
    records = [f, tactic, repair, a, c, p]
    for kind in sorted({r["kind"] for r in records}):
        dest = ROOT / "datasets" / kind / "pilot.jsonl"
        dest.parent.mkdir(exist_ok=True)
        dest.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in records if r["kind"] == kind))


if __name__ == "__main__":
    main()
