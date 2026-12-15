"""Exercise proof-context preflight using the recorded LexMin prompt, without a provider call."""
import json
from unittest.mock import patch

from capture_counting import capture, preflight
from pilot_snapshot import ROOT, check


def main():
    attempt = json.loads((ROOT / "datasets/lexmin/evidence/authoring.jsonl").read_text())
    prompt = attempt["prompt"]
    target = attempt["target"]
    with patch("capture_counting.subprocess.check_output", side_effect=AssertionError("provider contacted")):
        try:
            capture(target, prompt)
        except ValueError as exc:
            check("Variable name `h` is not explicitly referenced" in str(exc), str(exc))
        else:
            raise ValueError("accepted a warning in the supplied context")

    repaired = prompt.replace("if h : 0 < m", "if _h : 0 < m", 1)
    preflight(target, repaired)
    extra_hole = repaired.replace("theorem greedy_first ",
                                  "theorem incomplete : True := by sorry\n\ntheorem greedy_first ", 1)
    try:
        preflight(target, extra_hole)
    except ValueError as exc:
        check(str(exc).count("declaration uses `sorry`") == 2, str(exc))
    else:
        raise ValueError("accepted a hole in an earlier declaration")
    print("Preflight rejected the archived context and the extra hole, and accepted the repaired context.")


if __name__ == "__main__":
    main()
