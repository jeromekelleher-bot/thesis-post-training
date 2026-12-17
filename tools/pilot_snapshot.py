"""Build the pilot's historical Thesis modules separately from the working tree."""
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import zipfile
from contextlib import contextmanager
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
INVENTORY = ROOT / "inventory/results.json"
ARCHIVE = ROOT / "datasets/evaluation/pilot-sources.zip"


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def check(condition, message):
    if not condition:
        raise ValueError(message)


def git_file(revision, path):
    proc = subprocess.run(["git", "show", f"{revision}:{path}"], cwd=ROOT,
                          text=True, capture_output=True)
    if proc.returncode == 0:
        return proc.stdout
    inv = json.loads(INVENTORY.read_text())
    if revision == inv["formal_revision"] and path.startswith("lean/"):
        with zipfile.ZipFile(ARCHIVE) as archive:
            text = archive.read(path).decode()
    else:
        check(revision == inv["source_revision"], f"unknown revision {revision}")
        text = (ROOT / path).read_text()
    check(sha(text) == inv["historical_files"][path], f"missing verified snapshot {revision}:{path}")
    return text


def historical_build(inv):
    sources = {}
    for name, digest in inv["historical_files"].items():
        if name.startswith("lean/"):
            text = git_file(inv["formal_revision"], name)
            check(sha(text) == digest, f"historical source mismatch: {name}")
            sources[Path(name).relative_to("lean")] = text
    return build_package(sources)


@contextmanager
def build_package(sources, targets=(), seed=None):
    """Share locked third-party packages and build project oleans from the selected sources.
    Lake reuses a seeded artifact if its trace agrees with its inputs. The trace does not cover the
    artifact's own contents, so seed only from a build that can be trusted."""
    with tempfile.TemporaryDirectory(prefix="thesis-replay-") as directory:
        work = Path(directory)
        for name, text in sources.items():
            dest = work / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(text)
        packages = LEAN / ".lake/packages"
        lock = json.loads((work / "lake-manifest.json").read_text())
        # A changed dependency lock gets its own checkout through Lake.
        if (work / "lake-manifest.json").read_bytes() == (LEAN / "lake-manifest.json").read_bytes() and all(
            (packages / p["name"]).is_dir() and subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=packages / p["name"], text=True).strip() == p["rev"]
            for p in lock["packages"]
        ):
            (work / ".lake").mkdir()
            (work / ".lake/packages").symlink_to(packages, target_is_directory=True)
        if seed is not None and seed.is_dir():
            shutil.copytree(seed, work / ".lake/build", symlinks=True)
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        subprocess.run(["lake", "build", *targets], cwd=work, env=env, check=True, stdout=subprocess.PIPE)
        path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                      cwd=work, env=env, text=True).strip()
        yield work, path
