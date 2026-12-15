"""Submit one tool-free module-authoring prompt from stdin and emit its JSONL evidence row."""
import argparse
import json
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone

MODEL = "claude-sonnet-5-5"
SYSTEM = "Write Lean 4.36 source only, without markdown or commentary. Use no sorry or custom axioms."


def capture(target, prompt):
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
    return dict(target=target, utc=datetime.now(timezone.utc).isoformat(timespec="seconds"),
                provider=f"Claude Code {version}", model=MODEL, tools=[], system=SYSTEM,
                prompt=prompt, proposal=code, usage=payload.get("modelUsage", {}),
                reported_usd=payload.get("total_cost_usd"),
                duration_ms=payload.get("duration_ms", round((time.monotonic() - start) * 1000)),
                provider_error=failed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", help="module or task name for the evidence record")
    args = parser.parse_args()
    prompt = sys.stdin.read()
    if not prompt.strip():
        parser.error("provide the authoring prompt on stdin")
    row = capture(args.target, prompt)
    print(json.dumps(row, ensure_ascii=False))
    return int(row["provider_error"])


if __name__ == "__main__":
    raise SystemExit(main())
