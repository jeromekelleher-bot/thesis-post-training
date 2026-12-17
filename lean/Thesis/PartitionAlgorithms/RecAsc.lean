module

public import Thesis.Algorithms.RecGenCost
public import Thesis.PartitionAlgorithms.Enumeration
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# RecAsc (Chapter 5)

Source: `thesis/gap/gap.tex`.

| Source | Lines | Declarations |
|---|---|---|
| `alg-rec-asc` | 285–299 | `recAsc`, `whileLoop`, `run` |
| correctness | 252–263 | `run_exact`, `correct` |
| `the-ti-alg-rec-asc` | 336–346 | `total_invocations` |
| `cor-ai-alg-rec-asc` | 361–368 | `average_invocations` |
| `cor-alg-rec-asc-cat` | 378–387 | `constant_amortised` |
| derivation from RecGen | 245–250 | `agrees_with_recGen` |

Listing line numbers: 1 `x ← m`, 2 while `2x ≤ n`, 3 `a_k ← x`, 4 RecAsc(n - x, x, k + 1),
5 `x ← x + 1`, 6 end while, 7 `a_k ← n`, 8 visit `a_1 … a_k`.

Line 1 is the first statement of the body and lies outside the loop, so it runs exactly once in
every invocation. The number of invocations is therefore the frequency of line 1 in the log.

The proof on lines 382–386 assumes that the cost of one invocation, without its recursive
calls, is constant. One invocation can run the loop many times, so only the total is bounded.
`constant_amortised` counts every executed operation and needs no such assumption.
-/

namespace Thesis.RecAsc

open Thesis.IRC Thesis.Listing Thesis.PartitionAlgorithms

mutual

/-- One invocation of the listing. -/
def recAsc (n m k : Nat) : Machine Unit := do
  let x ← assign 1 m
  whileLoop n x k
partial_fixpoint

/-- Lines 2–8 of an invocation whose local variable holds x. -/
def whileLoop (n x k : Nat) : Machine Unit := do
  if ← test 2 (2 * x ≤ n) then
    writeCell 3 k x
    recAsc (← minus n x) x (k + 1)
    let x ← assign 5 (x + 1)
    whileLoop n x k
  else
    writeCell 7 k n
    let _ ← output 8 k
partial_fixpoint

end

/-- Run RecAsc(n, m, 1) on an array with arbitrary initial contents. -/
def run (n m : Nat) (cells : Array Nat) : Option Memory :=
  (recAsc n m 1 ⟨cells, []⟩).map (·.2)

/-- Relations between the line frequencies from line 2 to the end of an invocation,
including all the invocations below it. -/
structure LoopCounts (ops : List Op) : Prop where
  calls : freq ops 1 + 1 = (outputs ops).length
  body : freq ops 3 = freq ops 1 ∧ freq ops 5 = freq ops 1
  guard : freq ops 2 = freq ops 1 + (outputs ops).length
  final : freq ops 7 = (outputs ops).length ∧ freq ops 8 = (outputs ops).length
  total : ops.length = 4 * freq ops 1 + 3 * (outputs ops).length

theorem loop_run (n x : Nat) (front spare : List Nat) (log : List Op) (hx : 0 < x) (hxn : x ≤ n)
    (hroom : n ≤ spare.length) :
    ∃ spare' ops, whileLoop n x (front.length + 1) ⟨(front ++ spare).toArray, log⟩ =
        some ((), ⟨(front ++ spare').toArray, ops.reverse ++ log⟩) ∧
      spare'.length = spare.length ∧ outputs ops = (ircs id n x).map (front ++ ·) ∧
      LoopCounts ops := by
  obtain ⟨c, spare, rfl⟩ : ∃ c rest, spare = c :: rest :=
    List.exists_cons_of_length_pos (by omega)
  simp only [List.length_cons] at hroom
  by_cases h : 2 * x ≤ n
  · obtain ⟨s1, o1, r1, l1, v1, c1⟩ := loop_run (n - x) x (front ++ [x]) spare
      (.assign 1 :: .write 3 (front.length + 1) x :: .test 2 true :: log) hx (by omega) (by omega)
    obtain ⟨s2, o2, r2, l2, v2, c2⟩ := loop_run n (x + 1) front (x :: s1)
      (.assign 5 :: (o1.reverse ++ .assign 1 :: .write 3 (front.length + 1) x ::
        .test 2 true :: log)) (by omega) (by omega) (by simp; omega)
    refine ⟨s2, .test 2 true :: .write 3 (front.length + 1) x :: .assign 1 ::
      (o1 ++ .assign 5 :: o2), ?_, by simp at l2 ⊢; omega, ?_, ?_⟩
    · simp at r1 r2
      rw [whileLoop]
      simp [h, write_at, minus_run (show x ≤ n by omega), recAsc, r1, r2]
    · rw [RecGen.recgen_ircs_branch id n x ⟨hx, by omega⟩, List.map_append, ← v2, List.map_map]
      have e : (front ++ ·) ∘ (x :: ·) = ((front ++ [x]) ++ · : List Nat → List Nat) := by
        funext p; simp
      rw [e]
      simp only [id, ← v1]
      simp [outputs]
    · obtain ⟨a1, a2, a3, a4, a5⟩ := c1
      obtain ⟨b1, b2, b3, b4, b5⟩ := c2
      simp only [outputs] at a1 a3 a4 a5 b1 b3 b4 b5
      constructor <;> simp [Op.line, outputs] <;> omega
  · refine ⟨n :: spare, [.test 2 false, .write 7 (front.length + 1) n,
      .output 8 (front ++ [n])], ?_, by simp, ?_, ?_⟩
    · have out := output_at 8 (front ++ [n]) spare
      simp at out
      rw [whileLoop]
      simp [h, write_at, out]
    · rw [RecGen.recgen_ircs_stop id id_mono n x hx hxn (by simp only [id]; omega)]
      simp [outputs]
    · constructor <;> simp [Op.line, outputs]
termination_by (n, n - x)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-- RecAsc(n, m, 1) halts on any array with at least n cells and visits the ordered enumeration
of the ascending compositions of n with first part at least m. There is one invocation, one
failed loop test and one execution of lines 7 and 8 for every visit. The log has 7c - 3
operations for c visits. -/
theorem run_exact {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (cells : Array Nat)
    (hsize : n ≤ cells.size) :
    ∃ final, run n m cells = some final ∧ outputs final.log = ircs id n m ∧
      freq final.log 1 = C id n m ∧ freq final.log 8 = C id n m ∧
      final.log.length + 3 = 7 * C id n m := by
  obtain ⟨l⟩ := cells
  obtain ⟨spare, ops, eq, _, vis, cnt⟩ :=
    loop_run n m [] l [.assign 1] hm hmn (by simpa using hsize)
  have vis : outputs ops = ircs id n m := by simpa using vis
  have count : (outputs ops).length = C id n m := by
    rw [vis, length_ircs, counter_eq_C id id_pos n m hm]
  obtain ⟨a1, a2, a3, a4, a5⟩ := cnt
  refine ⟨⟨spare.toArray, (.assign 1 :: ops).reverse⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp at eq
    simp [run, recAsc, eq]
  · rw [← vis]; simp [Memory.log, outputs]
  · simp [Memory.log, Op.line]; omega
  · simp [Memory.log, Op.line]; omega
  · simp [Memory.log]; omega

/-- Lines 252–257. The run visits each ascending composition of n with first part at least m
once, in lexicographic order. -/
theorem correct {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (cells : Array Nat)
    (hsize : n ≤ cells.size) :
    ∃ final, run n m cells = some final ∧
      (∀ p, p ∈ outputs final.log ↔ Bounded id n m p) ∧
      (outputs final.log).Pairwise (List.Lex (· < ·)) ∧ (outputs final.log).Nodup := by
  obtain ⟨final, eq, vis, _⟩ := run_exact hm hmn cells hsize
  refine ⟨final, eq, ?_⟩
  rw [vis]
  exact ⟨mem_ircs_iff id id_pos n m hm, ircs_pairwise_lex id id_pos n m hm,
    ircs_nodup id id_pos n m hm⟩

section
variable {n : Nat} (hn : 0 < n) (cells : Array Nat) (hsize : n ≤ cells.size)
include hn hsize

/-- `the-ti-alg-rec-asc`, lines 336–346. -/
theorem total_invocations :
    ∃ final, run n 1 cells = some final ∧ freq final.log 1 = partitionCount n := by
  obtain ⟨final, eq, _, f, _⟩ := run_exact (m := 1) (by omega) hn cells hsize
  exact ⟨final, eq, f.trans (C_id hn)⟩

/-- `cor-ai-alg-rec-asc`, lines 361–368. -/
theorem average_invocations :
    ∃ final, run n 1 cells = some final ∧
      (freq final.log 1 : ℚ) / partitionCount n = 1 := by
  obtain ⟨final, eq, f⟩ := total_invocations hn cells hsize
  have := partitionCount_pos n
  exact ⟨final, eq, by rw [f]; exact div_self (Nat.cast_ne_zero.mpr this.ne')⟩

/-- `cor-alg-rec-asc-cat`, lines 378–387. The whole run executes 7p(n) - 3 operations: array
accesses, tests, local assignments and visits. -/
theorem constant_amortised :
    ∃ final, run n 1 cells = some final ∧ final.log.length = 7 * partitionCount n - 3 := by
  obtain ⟨final, eq, _, _, _, f⟩ := run_exact (m := 1) (by omega) hn cells hsize
  rw [C_id hn] at f
  exact ⟨final, eq, by omega⟩

end

/-- Lines 245–250. RecAsc visits the same sequence as RecGen with σ(x) = x and makes the same
number of invocations. -/
theorem agrees_with_recGen {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (cells : Array Nat)
    (hsize : n ≤ cells.size) :
    ∃ final log, run n m cells = some final ∧ RecGen.trace id n m = some log ∧
      outputs final.log = RecGen.visitRows log ∧ freq final.log 1 = log.count .enter := by
  obtain ⟨final, eq, vis, f, _⟩ := run_exact hm hmn cells hsize
  obtain ⟨log, tr, rows, calls, _⟩ := RecGen.exact_counts id id_pos id_mono hm hmn
  exact ⟨final, log, eq, tr, vis.trans rows.symm, f.trans calls.symm⟩

end Thesis.RecAsc
