"""Collect and independently classify one tool-free proof attempt in the historical environment."""
import argparse
import json
import subprocess
import tempfile

from validate_datasets import (ROOT, INVENTORY, sha, check, classify, context,
                               pinned_environment, historical_build, records, rejection_reason)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("id", choices=["feasible.proof", "alladi.repair", "ruleasc.program", "ruleasc.block_writes"])
    parser.add_argument("--historical", action="store_true", help="repeat the exact original prompt, including any hint")
    args = parser.parse_args()
    inv = json.loads(INVENTORY.read_text())
    cases = [r for path in (ROOT / "datasets").glob("*/pilot.jsonl") for r in records(path)]
    record_id = "ruleasc.program" if args.id == "ruleasc.block_writes" else args.id
    record = next(r for r in cases if r["id"] == record_id)
    historical = next(a for a in records(ROOT / "datasets/evaluation/fresh_attempts.jsonl")
                      if a["record_id"] == record_id)
    declaration = record["declaration"]
    if args.id == "ruleasc.block_writes":
        if args.historical:
            parser.error("the machine-only target has no original pilot prompt")
        code = record["machine_task"]["prompt_context"]
        declaration = record["machine_task"]["declaration"]
    elif args.historical:
        code = historical["prompt_context"]
        family = next(f for f in inv["results"] if f["id"] == record["family"])
        check(sha(code) == family["first_attempt_context_sha256"], "historical prompt drift")
    else:
        code = context(record, inv["formal_revision"])
    prompt = historical["instructions"] + "\n\n" + code
    with tempfile.TemporaryDirectory() as work:
        call = subprocess.run(
            ["claude", "-p", "--output-format", "json", "--model", historical["model"],
             "--tools", "", "--disable-slash-commands", "--no-session-persistence",
             "--strict-mcp-config", "--setting-sources", "", "--system-prompt", historical["system_prompt"]],
            cwd=work, input=prompt, text=True, capture_output=True, timeout=300)
    response = json.loads(call.stdout)
    usage = response["modelUsage"]
    if not call.returncode and not response.get("is_error"):
        check(historical["model"] in usage, f"unexpected model usage: {list(usage)}")
    version = subprocess.check_output(["claude", "--version"], text=True).split()[0]
    candidate = response.get("result", "").strip()
    if candidate.startswith("```") and candidate.endswith("```"):
        candidate = candidate.split("\n", 1)[1][:-3].rstrip()
    metadata = {}
    if call.returncode or response.get("is_error"):
        accepted, diagnostic = False, "provider error"
    else:
        with pinned_environment(historical_build(inv)):
            accepted, diagnostic = classify(code, candidate, declaration)
            if not accepted:
                metadata["rejection"] = rejection_reason(code, candidate, declaration, diagnostic)
    print(json.dumps(dict(record_id=args.id, formal_revision=inv["formal_revision"], model=historical["model"],
                          client=f"Claude Code {version}", tools=[], session=historical["session"],
                          system_prompt=historical["system_prompt"], instructions=historical["instructions"],
                          prompt_context=code, prompt_sha256=sha(code), candidate=candidate, accepted=accepted,
                          diagnostic=diagnostic, **metadata, usage=usage, cost_usd=response.get("total_cost_usd"),
                          latency_ms=response.get("duration_ms"), provider_error=bool(call.returncode or response.get("is_error"))),
                     ensure_ascii=False))


if __name__ == "__main__":
    main()
