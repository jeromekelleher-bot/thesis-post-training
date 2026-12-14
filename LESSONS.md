# Phases 0 and 1

Three author-reviewed targets have kernel-checked proofs. The pilot produced six curated records
and three independent proof attempts. The review covered the mathematical statements and boundary
conventions. The author estimated less than one active minute across both decisions.

| Source result | Evidence | Fresh proof attempt | Reported fresh cost |
|---|---|---|---|
| Feasible initial parts | The one-part case gives x=n. In the other case the witness is [x,n−x]. A real first proof attempt failed until it used positivity of σ(x). The original error and the goals around `constructor` replay. | Accepted on first submission | $0.014980 |
| Alladi table row | Separating first part 1 from first part at least 3 gives the corrected expression. Part 2 can occur only at the head. At n=1 the printed expression is −1 and the admissible count is 1. | Accepted on first submission | $0.020114 |
| RuleAsc | A two-branch traversal describes consecutive segments of the literal machine. The machine halts with fuel 3p(n)−1, visits the positive sorted lists once in lexicographic order, and makes 2p(n)−1 charged writes. A bijection identifies the visited lists with Mathlib partitions. | Accepted on first submission | $0.010378 |

## What the experiments measured

Each fresh Claude Sonnet 5.5 process received only the pre-declaration Lean prefix and the
target. For RuleAsc it also received the signatures of the imported trace and write-balance
results. Each process ran in an empty directory with tools disabled. The prompts, candidates,
CLI version, usage and latency are saved. These are three theorem-completion tasks. The RuleAsc
attempt tests composition of available lemmas. Building its machine and discovering the
correctness invariant took separate work. All three families are reserved as pilot evidence.

The three fresh calls totalled **$0.045472** at the CLI's reported list price. Two discarded
Claude Opus 5.5 authoring sessions on RuleAsc stopped before producing a proof and cost
$1.0485752 combined at the reported rate. Their public tool-event summaries are retained.
Codex implemented the reference proofs with compiler feedback. Its cost and per-result active
author minutes were unavailable. The measured Claude subtotal is $1.0940472 across the three
source results. This is a partial cost measure. A subscription bill may differ.

The first-pass consumer success rate was 3/3. Six curated records have distinct IDs but represent
only three source results. Feasibility alone supplies a proof, a tactic transition and a
compiler repair. Reporting those as three independent theorems would inflate yield.

## What the checks established

- A Python partition enumerator and the interpreter agreed on every ordered visit through
  n=25. The Python listing and Lean also agreed on every write index and visit boundary. At
  n=12, the archived tape has exactly 155 matching marks. The first two initialize the array,
  leaving 153 charged writes for 77 visits. The figure's printed total is 154.
- Under Alladi's gap rule the repaired counting expression agrees with an independently computed
  distinct-odd subset count for 1 ≤ n ≤ 25. The Mathlib-based Lean evaluator was also checked
  through n=10. The proof establishes the counting-expression repair for all n. The literature's
  distinct-odd partition identity remains a separate theorem.
- Both the explicit inner-loop recursion and the `Std.Do`/`mvcgen` version prove the same
  index/write invariant. The explicit transition relation additionally exposes write indices,
  visit boundaries and fuel exhaustion directly. Use it for the other costed listings.
  The pinned toolchain deprecates the older `mvcgen` spelling, which the comparison uses locally.
- The array model retains the live prefix. A transition to the next iteration can read only the
  last two live parts. Charged write indices are bounded by the size of the generated partition.
  The proof concerns the thesis listing at this abstraction level.
- Each complete proof is checked against the three standard Lean axioms. The only external Lean
  library required by this batch is Mathlib and its locked dependencies. PaperLib's partition
  identities remain candidates for later batches.

**Next batch.** Prove the fundamental bijection and the Chapter 3 enumeration recurrence, then
reuse them to verify RecGen. These targets extend the feasibility proof and supply an independent
counting implementation. Capture cost telemetry from the start of each proof-authoring attempt.
