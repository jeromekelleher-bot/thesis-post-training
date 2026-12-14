"""Capture one new tool-free Claude Code attempt; write one JSON record to stdout."""
import argparse
import json
import subprocess
import tempfile

from validate_datasets import ROOT, context, records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("id", choices=["feasible.proof", "alladi.repair", "ruleasc.program"])
    args = parser.parse_args()
    inv = json.loads((ROOT / "inventory/results.yaml").read_text())
    cases = [r for path in (ROOT / "datasets").glob("*/pilot.jsonl") for r in records(path)]
    r = next(r for r in cases if r["id"] == args.id)
    historical = next(a for a in records(ROOT / "datasets/evaluation/fresh_attempts.jsonl")
                      if a["record_id"] == args.id)
    code = context(r, inv["formal_revision"])
    # Preserve exactly the already published interface excerpt for imported RuleAsc lemmas.
    old = historical["prompt_context"]
    if old.startswith("/- Available in imported "):
        code = old.split("-/\n", 1)[0] + "-/\n" + code
    prompt = historical["instructions"] + "\n\n" + code
    with tempfile.TemporaryDirectory() as work:
        call = subprocess.run(
            ["claude", "-p", "--output-format", "json", "--model", historical["model"],
             "--tools", "", "--disable-slash-commands", "--no-session-persistence",
             "--strict-mcp-config", "--setting-sources", "", "--system-prompt", historical["system_prompt"]],
            cwd=work, input=prompt, text=True, capture_output=True, timeout=300,
        )
    response = json.loads(call.stdout)
    result = dict(record_id=r["id"], formal_revision=inv["formal_revision"],
                  client=subprocess.check_output(["claude", "--version"], text=True).strip(),
                  system_prompt=historical["system_prompt"], instructions=historical["instructions"],
                  prompt_context=code, tools=[], model=list(response.get("modelUsage", {})),
                  cost_usd=response.get("total_cost_usd"), latency_ms=response.get("duration_ms"),
                  provider_error=bool(call.returncode or response.get("is_error")),
                  candidate=response.get("result", ""))
    print(json.dumps(result, ensure_ascii=False))


if __name__ == "__main__":
    main()
