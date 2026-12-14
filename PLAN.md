# Plan: Post-training data from "Encoding Partitions As Ascending Compositions" (Kelleher, 2005)

## Context

The goal is to turn the formal content of the PhD thesis (`thesis/`) into Lean 4 / Mathlib
formalizations with complete proofs, and to collect everything produced along the way as
mathematical post-training data. The point is **to learn how mathematical post-training data is
made, using a domain the author knows well**. New results are not the aim. Decisions so far:

- **Scope:** all three layers: (a) the pure mathematics, (b) correctness of the algorithms,
  (c) exact read/write operation counts.
- **Prover:** Claude Code agents working in this repo against Mathlib with compiler feedback. Their
  full trajectories, including failures, are kept as data.
- **Consumer:** a learning exercise first. Use simple JSONL with provenance, and treat a written
  "lessons learned" as a first-class output. Defer HF packaging and licensing.

The thesis suits this well. Chapters 3–5 (`irc/irc.tex`, `girc/girc.tex`, `gap/gap.tex`)
contain about 95 formal items: 19 definitions, 22 theorems, 12 lemmas, 7 corollaries,
13 line-frequency lemmas, 12 read/write-count theorems and 12 algorithms. All are elementary
(finite combinatorics, induction, floors), so complete proofs are realistic. The author can also
judge whether a formalization is faithful, which is the hardest step in autoformalization
pipelines. Chapters 1, 2 and 6 (`intro`, `litrev`, `cfw`) and the empirical timing tables are out of
scope for formalization.

This file is the plan for the whole project. **Step 0 of execution copies it to `PLAN.md` at the repo root.**

## State of the art this plan draws on (as of late 2026)

- **Pipelines are formalize, then filter by compiler, then check semantics.** Examples: Lean Workbook, Numina-ATF,
  StepFun-Formalizer and CriticLean/FineLean. Compilation is cheap. Checking that a formalization is
  *faithful* is the bottleneck, so it gets an explicit gate here (Phase 2).
- **Several kinds of data, not only statement→proof pairs.** These include autoformalization pairs, informal↔formal
  proof alignment, tactic-state/next-tactic pairs, compiler-error→repair pairs, critic data
  (faithful vs. misformalized) and RL items with verifiable rewards.
- **Verified code is a separate genre** (VERINA, CLEVER). Each item is a spec, an implementation and a
  correctness proof. Agentic provers now come close to saturating the proof part, so the
  *specification* is where the value lies. Layers (b) and (c) here fall into this genre.
- **Blueprints** (`leanblueprint`) link LaTeX statements to Lean declarations with a
  dependency graph. The thesis is LaTeX already, so this fits naturally.
- **Prior Lean work to reuse:** Mathlib `Nat.Partition`, `Composition` (with card = 2^(n−1)), `List.Lex`;
  Euler's distinct-equals-odd theorem in Mathlib `Archive/Wiedijk100Theorems/Partition`; and a Lean
  Rogers–Ramanujan formalization (Lau–Lee–Ono, arXiv 2607.01544) for the stretch goals.
- **Contamination:** the thesis and the derived paper (Kelleher & O'Sullivan, arXiv 2009) are
  public, so models have probably seen them. This does not matter for a learning exercise. Any held-out
  evaluation would need to rely on the *novel* items (errata repairs, new proofs, generalizations).

## Inventory of formal content (to be turned into `inventory/results.yaml`)

Each entry gets: thesis label, chapter, kind (def/lemma/thm/cor/alg/linefreq/rw-count/asymptotic/empirical),
informal statement (LaTeX), dependencies, tier, Lean declaration name and status.

| Group | Thesis items (labels) | Tier |
|---|---|---|
| IRC basics (Ch3) | def-composition, def-interpart-restriction, def-sirc/nirc, C(n,m), feasible initial part; lem-n-feasible, lem-x-feasible-forward/backward, the-feasible-initial-parts, the-sirc-bijection, lem-conditional-restriction-functions-nondecreasing | easy |
| Enumeration (Ch3) | the-nirc-sum, the-nirc (2-term recurrence), alg-tabulate (DP = recurrence); worked examples (σ = 1, x, x+1, x+2, GG, Schur, rx); OEIS table values | easy–med |
| Generation theory (Ch4) | lex order def, lexmin, lexsucc; the-contiguity-of-feasible-initial-parts, cor-nondecreasing-n-feasible, lem-a_k-1-can-be-increased, the-lexsucc, the-lexmin | medium |
| Terminal theory (Ch4) | def-terminal/nonterminal; lem-nonterminal-lexmin-two-parts, the-nonterminal-lexsucc, the-ntirc | medium |
| General algorithms (Ch4) | RecGen, LexMin, RuleGen, LexMin′, AccelGen: correctness theorems, lem-lexmin-terminal-nonterminal; line-freq lemmas; reads/writes (2C, 2C−1, 2T, 2C−1); CAT | hard |
| Partition identities (Ch5) | the-nac-iter, the-ntac-iter, floor lemmas, lem-ascending-tail-ones, the-ntac / cor-ntac (T = p(n)−p(n−2)), cor-nnac (#{2x>y} = p(n−2)); the-ak-pn (Σ⌊(x+y)/(x+1)⌋ identity + odd-sum corollary); "#1s in all partitions = Σ_{j<n} p(j)"; Ruskey lem-ti-alg-rec-desc-ndcf; p(n−1) < p(n) | medium |
| Partition algorithms (Ch5) | RecAsc, RuleAsc, AccelAsc (instances of the general ones), RecDesc (Ruskey), RuleDesc, AccelDesc (Zoghbi–Stojmenović): invocation counts p(n)+p(n−1), reads/writes (e.g. Σp(x)−n, 2p(n)−p(n−2)−2, p(n)+p(n−2)−2); eqn-sum-pn-m-n′ | hard |
| Out of scope / stretch | Asymptotic corollaries (O(n^{−1/6}), Hardy–Ramanujan / Odlyzko); timing tables; identity table (Rogers–Ramanujan, Göllnitz–Gordon, Schur, Alladi): full proofs are a stretch goal, finite checks for n ≤ N are in scope | stretch |

### Errata found while reading (each becomes a "statement repair / critic" data item)

These are suspected. Phase 2 checks each one computationally before it is recorded.
1. Ch3 identity table (Alladi, σ = x+6+[x even]): the formula `C(n,2) − C(n,1) + C(n,3)` should be `C(n,1) − C(n,2) + C(n,3)`.
   The Göllnitz row `C(n,3) − C(n,2) + C(n,4)` probably has the same sign/argument slip.
2. Multiplicative restriction σ(x) = ⌈γx⌉ + [⌈γ⌉ = γ] fails for non-integer rational γ when γx ∈ ℤ
   (γ = 3/2, x = 2). The correct form is σ(x) = ⌊γx⌋ + 1.
3. In the Göllnitz–Gordon feasibility example, the "or x = n" case is dropped.
4. Lex-order definition: `t < min(k,l)` should be `≤`. The recursive form is missing `a₁ = b₁` in its second disjunct.
5. lem-a_k-1-can-be-increased: `a_{k−1} + a_{k+1}` should be `a_{k−1} + a_k`.
6. lem-nonterminal-lexmin-two-parts: `M(m,m)` should be `M(n,m)`.
7. cor-alg-rec-desc-cat: `1 + p(n)/p(n−1)` should be `1 + p(n−1)/p(n)`.
8. lem-mx-leq-n…: the inequality `n/m ≤ ⌊n/m⌋` is the wrong way round.
9. RuleDesc listing: `d_q` should be `d_k`. the-ntac-iter's proof cites itself instead of the-ntirc.
10. Proof gaps (the statements are probably fine): the-ntirc only argues about 2-part compositions. The
    induction ranges in the-ntac are `3 < n'` (it should be `≤`), with implicit side conditions.

## Lean design decisions

- **Project:** `lean/` is a Lake project `Thesis`, pinned to a recent Mathlib release. It has
  `Thesis/IRC/{Basic,Feasible,Enumeration,Examples}.lean`, `Thesis/Generation/{Lex,LexMin,Succ,Terminal}.lean`,
  `Thesis/Algorithms/{Model,RecGen,RuleGen,AccelGen,Asc,Desc}.lean` and `Thesis/Partitions/{Bridge,Terminal,AkPn,Ones}.lean`.
- **Core encoding:** a composition is `List ℕ` with an all-positive predicate. σ is `ℕ → ℕ` with
  the hypothesis `∀ x, 0 < σ x` (plus `Monotone σ` where the thesis needs nondecreasing).
  `IsIRC σ n l : Prop`. A computable `ircs σ n m : Finset (List ℕ)` is built by the fundamental
  bijection, with a lemma `l ∈ ircs σ n m ↔ IsIRC σ n l ∧ m ≤ l.head`. This gives `decide` and `#eval`
  for free on small cases.
- **Bridges to Mathlib:** ascending compositions ≃ `Nat.Partition n` (so p(n) = `Fintype.card (Nat.Partition n)`),
  and σ = 1 IRCs ≃ `Composition n`. Lex order is `List.Lex (· < ·)`.
- **Algorithms in three layers:**
  1. *Spec:* the `Finset` plus "lex-sorted, no duplicates".
  2. *Functional:* recursive definitions such as `recGen σ n m : List (List ℕ)`, proved equal to the sorted spec.
  3. *Imperative:* each listing becomes an explicit small-step **state machine** (`structure St`
     with the array as `ℕ → ℕ`, the locals, the program counter, `reads`/`writes` counters and an emitted
     visit log). `run` takes a fuel bound. Proofs use loop invariants. Read/write counts become
     theorems such as `(run (ruleAsc n)).reads = 2 * p n`. In Phase 0, spike Lean's `Std.Do`/`mvcgen`
     on one algorithm (LexMin) against the hand-rolled state machine, and pick one before scaling up.
  The general σ-algorithms are proved once. RecAsc, RuleAsc and AccelAsc are obtained by instantiating
  σ = id, which tests whether the generality pays off. The descending algorithms are standalone.
- **Test before proving:** every statement gets `example`/`decide` or `#eval` checks for n ≤ ~20
  (and `plausible` property tests where useful) before any proof effort, so false or misformalized
  statements surface early.

## Data products (all JSONL under `datasets/`, one schema per kind, each record with thesis label + git SHA)

1. **Autoformalization pairs:** informal statement (thesis LaTeX + required definitions) → Lean statement.
   Up to three variants per item: verbatim, cleaned and corrected.
2. **Proof items:** Lean statement + imports/context → complete proof, aligned with the thesis's informal proof
   (this supports both proof translation and proving).
3. **Tactic-level data:** (goal state, tactic, next state) extracted from the finished proofs with a tracing
   tool (LeanDojo-v2, Pantograph or `lean-training-data`; chosen in Phase 0).
4. **Agent trajectories:** cleaned Claude Code sessions (from `~/.claude/projects/...` transcripts,
   with paths and emails scrubbed), with compiler-error → repair pairs extracted.
5. **Critic / statement-repair data:** errata items (flawed statement, counterexample found by `decide`,
   corrected statement, proof). Deliberate near-miss misformalizations are paired with faithful ones.
6. **Verified-program items (VERINA-style):** pseudocode listing → Lean spec, implementation, correctness
   proof and op-count proof.
7. **Verifiable-answer RL items:** parametric computational questions (e.g. C_σ(n,m), T_σ(n,m),
   op counts for given σ, n), with answers checked by Lean `#eval`. Generated across σ families
   (x+d, x+d+[cond], rx, ⌊γx⌋+1) and deduplicated for diversity, so they do not become bulk filler.
8. **Augmentations:** specializations and generalizations, decomposition of big proofs into sorry-filled subgoal
   exercises, and *alternative proofs*. Examples: direct bijective proofs of the p(n−2) and Σ⌊(x+y)/(x+1)⌋ identities
   alongside the thesis's algorithmic proofs.

Realistic yield: a few hundred high-quality items, plus thousands of tactic steps and trajectory turns.
The main deliverable is understanding the pipeline and what each kind of data costs.

## Repo layout (new top-level dirs, leaving `thesis/` untouched)

```
PLAN.md  LESSONS.md
inventory/results.yaml        # one entry per thesis item (source of truth for status)
errata/ERRATA.md
blueprint/                    # leanblueprint, built from thesis LaTeX + \lean{} tags
lean/                         # Lake project `Thesis`
tools/                        # uv-run Python: tex extraction, dataset builders, validators
datasets/<kind>/*.jsonl  datasets/SCHEMA.md
```

## Phases

0. **Setup and spikes.** Install elan and the Lean toolchain, then the Mathlib cache. Disk is tight: about 18 GB
   free and Mathlib needs roughly 5–7 GB, so check first. Add `lean-lsp-mcp` (or similar) so agents can see goal states.
   Spike the state-machine vs. `mvcgen` choice on LexMin, and spike the tactic-extraction tool. Copy the plan to `PLAN.md`.
1. **Inventory.** A `tools/extract_tex.py` script pulls every theorem-like environment and algorithm from Ch3–5 into
   `inventory/results.yaml`, with dependencies taken from `\ref`s. Hand-review the tiers.
2. **Definitions and statements (faithfulness gate).** Write all definitions and *all* statements with `sorry`,
   tagged with thesis labels. Add small-n `decide`/`#eval` checks and confirm the errata. **Jerome reviews every
   statement against the thesis** before any proving; this review is the expensive human step. Record
   review time per item in LESSONS.md.
3. **Pure maths proofs.** In order: Ch3, then Ch4 theory (lexmin, lexsucc, contiguity, terminal),
   then Ch5 identities (T = p(n)−p(n−2), the ak-pn identity, the count of 1s, Ruskey's recurrence lemma, p(n−1) < p(n)).
4. **Algorithms.** LexMin, then RecGen, RuleGen, LexMin′ and AccelGen (correctness first, then op counts), then the
   σ = id instances, then RecDesc, RuleDesc and AccelDesc. Differential-test each Lean model against an
   independent Python reimplementation (the thesis Python is Python 2) and against the read/write traces in
   `thesis/graphics/algorithm-traces/` before proving.
5. **Stretch.** Bridge to the Lau–Lee–Ono Rogers–Ramanujan development for the σ = x+2 rows. Look at Euler (σ = x+1)
   via the Mathlib Archive. Investigate the open question in eqn-sum-pn-m-n′. Asymptotics stay out of scope.
6. **Data extraction and packaging.** Builders in `tools/` emit each kind of data. A validator re-elaborates every
   Lean-bearing record on its own.
7. **Write-up.** LESSONS.md: yield per thesis page, agent cost, how many statements failed faithfulness review
   and why, which data kinds were cheap or expensive, and what generalizes beyond this thesis.

**Agent orchestration:** the VM has 4 cores and 15 GB RAM, and Mathlib-heavy elaboration is memory hungry, so run at
most two concurrent Lean agents (separate worktrees, one chapter or file group each). `inventory/results.yaml` is the
shared status board.

## Verification

- `cd lean && lake build` succeeds. A `tools/check_axioms.py` script runs `#print axioms` on every tagged
  theorem and fails on `sorryAx`. It reports any `native_decide` (`Lean.ofReduceBool`) separately.
- Every inventory item is in status `proved`, or it is explicitly `out-of-scope` with a reason.
- Small-n `decide`/`#eval` checks pass for every statement. The errata counterexamples are reproduced in Lean.
- Algorithm models agree with the independent Python implementation on visit sequences and read/write counts for
  n ≤ 25 across several σ.
- `uv run tools/validate_datasets.py` re-compiles each record on its own and checks the schemas.
- The blueprint builds and shows the dependency graph fully green.
