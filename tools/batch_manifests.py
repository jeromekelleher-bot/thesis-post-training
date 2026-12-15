"""Read thesis batch manifests, excluding the generated chapter index and the pilot ledger."""
import json
from pathlib import Path

INVENTORY_DIR = Path(__file__).resolve().parents[1] / "inventory"


def batch_manifests():
    batches = {}
    for path in sorted(INVENTORY_DIR.glob("*.json")):
        if path.name == "chapters.json":
            continue
        manifest = json.loads(path.read_text())
        if "targets" in manifest:
            batches[path.stem] = manifest
    return batches
