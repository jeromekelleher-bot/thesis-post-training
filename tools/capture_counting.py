"""Submit a tool-free module or proof prompt from stdin and emit its JSONL evidence row."""
import argparse
import json
import re
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone

from pilot_snapshot import LEAN

MODEL = "claude-sonnet-5-5"
SYSTEM = "Write Lean 4.36 source only, without markdown or commentary. Use no sorry or custom axioms."


def preflight(target, prompt):
    """Elaborate the exact supplied context, allowing only the hole in the target."""
    header = re.search(r"^module$", prompt, re.M)
    if header is None or not prompt.rstrip().endswith(":="):
        raise ValueError("proof prompts must contain a Lean module ending at the target's :=")
    source = prompt[header.start():] + " by sorry\n"
    result = subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                             "--json", "--stdin"], input=source, text=True, cwd=LEAN,
                            capture_output=True, timeout=120)
    try:
        messages = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    except json.JSONDecodeError as exc:
        raise ValueError(result.stderr or result.stdout) from exc
    problems = [m for m in messages if m.get("severity") in ("warning", "error")]
    if len(problems) == 1 and problems[0].get("kind") == "hasSorry" and result.returncode == 1:
        start, end = problems[0]["pos"], problems[0]["endPos"]
        line = source.splitlines()[start["line"] - 1]
        if line[start["column"]:end["column"]] == target.rsplit(".", 1)[-1]:
            return
    details = "\n".join(f"line {m['pos']['line']}: {m['data']}" for m in problems)
    raise ValueError(f"strict proof-context preflight failed for {target}\n{details or result.stderr}")


def capture(target, prompt, *, proof=False):
    proof = proof or prompt.rstrip().endswith(":=")
    if proof:
        preflight(target, prompt)
    version = subprocess.check_output(["claude", "--version"], text=True).split()[0]
    command = ["claude", "-p", "--model", MODEL, "--output-format", "json", "--tools", "",
               "--disable-slash-commands", "--no-session-persistence", "--strict-mcp-config",
               "--setting-sources", "", "--system-prompt", SYSTEM]
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as cwd:
        try:
            response = subprocess.run(command, cwd=cwd, input=prompt, text=True, capture_output=True,
                                      timeout=600)
            try:
                payload = json.loads(response.stdout)
            except json.JSONDecodeError:
                payload = {"is_error": True, "result": response.stderr.strip() or "missing JSON response"}
            failed = bool(response.returncode or payload.get("is_error"))
        except subprocess.TimeoutExpired:
            payload = {"result": "provider call timed out"}
            failed = True
    code = payload.get("result", "").strip()
    if code.startswith("```") and code.endswith("```"):
        code = code.split("\n", 1)[1][:-3].rstrip()
    row = dict(target=target, utc=datetime.now(timezone.utc).isoformat(timespec="seconds"),
               provider=f"Claude Code {version}", model=MODEL, tools=[], system=SYSTEM,
               prompt=prompt, proposal=code, usage=payload.get("modelUsage", {}),
               reported_usd=payload.get("total_cost_usd"),
               duration_ms=payload.get("duration_ms", round((time.monotonic() - start) * 1000)),
               provider_error=failed)
    if proof:
        row["context_preflight"] = "passed"
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", help="module or task name for the evidence record")
    parser.add_argument("--proof", action="store_true", help="require a well-formed proof-completion context")
    parser.add_argument("--preflight-only", action="store_true", help="check a proof prompt locally and exit")
    args = parser.parse_args()
    prompt = sys.stdin.read()
    if not prompt.strip():
        parser.error("provide the authoring prompt on stdin")
    try:
        if args.preflight_only:
            preflight(args.target, prompt)
            return 0
        row = capture(args.target, prompt, proof=args.proof)
    except (ValueError, subprocess.TimeoutExpired) as exc:
        parser.exit(1, f"{exc}\n")
    print(json.dumps(row, ensure_ascii=False))
    return int(row["provider_error"])


if __name__ == "__main__":
    raise SystemExit(main())
