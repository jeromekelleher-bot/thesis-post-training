# Thesis post-training pilot

Phases 0 and 1 formalize three results from *Encoding Partitions as Ascending Compositions* and
turn them into replayable Lean post-training records. The author-approved targets and source
locations are in [the inventory](inventory/results.yaml). [LESSONS.md](LESSONS.md) reports the
proofs, independent attempts, measured costs and remaining scope.

## Reproduce the pilot

Use Python 3.10+ and elan with `lean` and `lake` on PATH. From the repository root:

```sh
cd lean
lake exe cache get Mathlib.Combinatorics.Enumerative.Partition.Basic Mathlib.Data.Finset.Card
lake build
cd ..
python3 tools/check_pilot.py
python3 tools/validate_datasets.py
```

Lake uses the committed Lean 4.36.0 toolchain and Mathlib lock. The finite checks compare
Lean's interpreter to an independent enumeration, including all 155 marks in the original
RuleAsc write tape. Dataset replay runs Lean on each task's saved context and checks its
expected outcome and axiom dependencies. No model credentials are required for replay.

The [dataset format](datasets/SCHEMA.md) describes the records and historical attempts.
Run `python3 tools/export_pilot.py` to regenerate the curated JSONL. The [project plan](PLAN.md)
covers the full thesis.

To collect a **new** model attempt, `python3 tools/attempt_pilot.py feasible.proof` writes a
JSON record to stdout. This optional command uses the signed-in Claude Code account. The
historical attempts are already included in the offline validation above.
