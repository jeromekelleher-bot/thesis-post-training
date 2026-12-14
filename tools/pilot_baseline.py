"""Compare source for the named definitions and target signatures submitted for author review."""
from pilot_program import declaration
from pilot_snapshot import ROOT, check, sha


def declaration_digest(source, name):
    body = declaration(source, name)
    if body.startswith("theorem "):
        body = body.split(" := ", 1)[0]
    return sha(body)


def verify_baseline(inv):
    for path, names in inv["definition_review"]["declarations"].items():
        source = (ROOT / path).read_text()
        for name, expected in names.items():
            check(declaration_digest(source, name) == expected,
                  f"review baseline changed: {path} / {name}")
