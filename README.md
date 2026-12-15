# Thesis post-training pilot

Phases 0 and 1 formalize three results from *Encoding Partitions as Ascending Compositions* and
turn them into replayable Lean post-training records. The author-approved targets and source
locations are in [the inventory](inventory/results.json). [LESSONS.md](LESSONS.md) reports the
proofs, independent attempts, measured costs and remaining scope.

## Reproduce the pilot

Use uv, Python 3.10+ and elan with `lean` and `lake` on PATH. From the repository root:

```sh
cd lean
lake exe cache get Mathlib.Combinatorics.Enumerative.Partition.Basic
lake build
cd ..
uv run tools/check_pilot.py
uv run tools/validate_datasets.py
uv run tools/validate_datasets.py --check-current
```

Lake uses the committed Lean 4.36.0 toolchain and Mathlib lock. The finite checks compare
Lean's interpreter to an independent enumeration, including all 155 marks in the original
RuleAsc write tape. Dataset replay runs Lean on each task's saved context and checks its
expected outcome and axiom dependencies. No model credentials are required for replay.

The [dataset format](datasets/SCHEMA.md) describes the records and historical attempts.
Run `uv run tools/export_pilot.py` to regenerate the curated JSONL. The [project plan](PLAN.md)
covers the full thesis.

To collect a **new** model attempt, `uv run tools/attempt_pilot.py feasible.proof` writes a
JSON record to stdout. This optional command uses the signed-in Claude Code account. The
historical attempts are already included in the offline validation above.


The historical validator builds the pilot's pinned Thesis modules in a temporary project.
A digest-checked source archive supports squash merges and shallow clones. Locked third-party
packages can share the local Lake cache. Each submitted proof compiles into a fresh module.
A second Lean process imports it and checks the transitive axioms directly. The separate
`--check-current` command compares the named definition bodies and theorem signatures
in the working tree with the proposed baseline for direct author review.

For a machine-only proof attempt, run `uv run tools/attempt_pilot.py ruleasc.block_writes > attempt.jsonl`.
Run `uv run tools/validate_datasets.py --attempts attempt.jsonl` to verify its classification.
The default capture uses a hint-free context. Pass `--historical` on an original target
to repeat its exact published prompt. The archived proof-mode experiment can be run from
`lean/` with `lake env lean spikes/InnerLoop.lean`.
