# Pilot records

Each line of `<kind>/pilot.jsonl` is one JSON object. All files are UTF-8. The six records
share stable IDs and three source families. The `pilot` split keeps every derivative with
its source. The two revision fields identify the historical thesis and formalization.

| Field | Meaning |
|---|---|
| `id`, `kind`, `family`, `split` | Record identity, replay mode and evaluation grouping. |
| `source_revision`, `informal` | Source commit and verbatim LaTeX at the inventory span. The separate `reviewed_target` gives the agreed mathematical reading. The repaired row also has an `alignment` note. |
| `formal_revision`, `context` | Lean commit, source path, number of prefix lines, and SHA-256 of those lines including line endings. The inventory also pins source files, toolchain and dependency lock. |
| `declaration`, `statement`, `completion` | Qualified target name, exact theorem header and proof term. A proof consumer receives only the prefix and the statement followed by `:=`. |
| `expected` | Success criterion for the finished proof or for the rejection/repair sequence. |

Proofs elaborate in fresh processes. Tactic records also replay the named step and compare both
goal snapshots. Compiler repairs include the rejected proof term and the observed diagnostic.
Critic records contain the counterexample values and link to the proof of the repair. The program
record links to the executable entry, source listing, cost theorem and supporting declarations.
The validator audits supporting declarations in a separate process from the consumer proof.

`evaluation/capture.json` preserves the actual failed feasibility edit and compiler observation.
`evaluation/fresh_attempts.jsonl` preserves the exact isolated prompts, returned proof terms,
outcomes, model settings, timings and reported costs. The first attempts preceded migration to
Lean's module header. The inventory pins those exact historical prompts by digest. Replay checks the target against the frozen declaration.
`evaluation/authoring_attempts.jsonl` records two unsuccessful external authoring sessions as
tool-event summaries. These summaries contribute to the cost denominator.
