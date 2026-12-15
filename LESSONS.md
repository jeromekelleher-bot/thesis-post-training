# Phases 0 and 1

The author approved (1) the boundary and charging conventions and (2) the three informal
target statements, reporting less than one active minute for those decisions together.
On 2026-12-15 the author confirmed the RuleAsc charging model after walking through the transition from [1,3] to [2,2]. The pilot produced six curated
records from three source results.

| Task | What the fresh process had to prove | First submission | Reported cost of this call (total authoring cost unknown) |
|---|---|---|---|
| Feasible initial parts | Construct both directions from the definitions, including the singleton case. | Accepted | $0.014980 |
| Alladi repair | Combine finite sets after the supplied `two_iff_head` lemma establishes where part 2 can occur. | Accepted | $0.020114 |
| RuleAsc charged writes | Combine the supplied visit count and block write balance. A hand-selected interface excerpt named the relevant imported lemmas. | Accepted | $0.010378 |
| RuleAsc block writes, review follow-up | Discover and prove the write/visit invariant from the machine and trace definitions. No solution lemmas or hand-selected interface excerpt were supplied. | Rejected | $0.018954 |

## What the experiments measured

The original three successes comprise **one definition-only proof and two lemma-composition
tasks**. The RuleAsc hint was selected with knowledge of the answer. The fourth, separate
attempt used induction on the event traversal. Its proof used deprecated tactic lemmas and
a simplification made no progress under the pinned compiler. The recorded rejection replays.
These results measure completion given a specific context. They provide no estimate of the
success rate for building an unseen generator and proving its correctness end to end.

The original three fresh calls cost $0.045472 at the CLI's reported list price. Two discarded
RuleAsc authoring sessions cost $1.0485752 combined. Including the follow-up call brings
the recorded subtotal to $1.1130012. Codex authoring costs and per-result active author
minutes were unavailable. All four prompts and compiler outcomes are retained separately
from the reference proofs. Every derivative remains in its source family's pilot split.

## What the checks established

- A Python partition enumerator and the interpreter agreed on every ordered visit through
  n=25. The Python listing and Lean also agreed on every write index and visit boundary. At
  n=12, the archived tape has exactly 155 matching marks. The first two initialize the array,
  leaving 153 charged writes for 77 visits. The figure's printed total is 154.
- Under Alladi's gap rule the repaired counting expression agrees with an independently computed
  distinct-odd subset count for 1 ≤ n ≤ 25. The Mathlib-based Lean evaluator was also checked
  through n=10. The proof establishes the counting-expression repair for all n. The literature's
  distinct-odd partition identity remains a separate theorem.
- The isolated `spikes/InnerLoop.lean` experiment compares two proofs of an index/write
  balance invariant. It uses the deprecated Std.Do proof mode on a toy loop. It establishes
  neither a fuel bound nor a comparison with current `Std.WP.vcgen` on RuleAsc.
- The RuleAsc interpreter takes loop-body steps. The source-labelled log records both
  reads (index and value), both charged writes, cursor increments and decrements, visits,
  and the initialization phase. Erasing the extra observations provably recovers the original
  run. For positive n, Lean proves 2p(n) reads, p(n) decrements and p(n)−1 increments.
  The independent transcription compares the entire tagged log through n=25.
- The original failed feasibility proof needed positivity of σ(x) for its two-part witness.
  The generalized theorem splits off x=n first and only needs positive x. For positive n,
  the Alladi membership bridge identifies Mathlib's composition rows with the same IsIRC
  predicate used in feasibility.
- The array model retains the live prefix. A transition to the next iteration can read only the
  last two live parts. Charged write indices are bounded by the size of the generated partition.
  The proof concerns the thesis listing at this abstraction level.
- Each complete proof is checked against the three standard Lean axioms. The only external Lean
  library required by this batch is Mathlib and its locked dependencies. PaperLib's partition
  identities remain candidates for later batches.

**Next batch.** Prove the fundamental bijection and the Chapter 3 enumeration recurrence, then
reuse them to verify RecGen. These targets extend the feasibility proof and supply an independent
counting implementation. Capture cost telemetry from the start of each proof-authoring attempt.
