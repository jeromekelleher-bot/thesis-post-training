"""Regression check for the distinction between candidate diagnostics and the axiom audit."""
from validate_datasets import check, check_proof


def main():
    # Ordinary compiler output is preserved for consumers such as the tactic record.
    code = 'theorem checked : True := True.intro\n#eval IO.println "candidate diagnostic"'
    check("candidate diagnostic" in check_proof(code, "checked"), "missing candidate output")
    try:
        check_proof("axiom unchecked : False\ntheorem dependent : False := unchecked", "dependent")
    except ValueError as exc:
        check("disallowed axiom unchecked" in str(exc), str(exc))
    else:
        raise ValueError("accepted a transitive nonstandard axiom")
    print("Separate axiom audit accepted the proof and rejected the axiom-dependent declaration.")


if __name__ == "__main__":
    main()
