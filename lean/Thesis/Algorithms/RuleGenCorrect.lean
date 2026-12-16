module

public import Thesis.Generation.LexSucc

@[expose] public section

namespace Thesis.RuleGen

open Thesis.IRC

/-- The first two cells hold the listing's seed, even when n = 1. -/
def seed (n m : Nat) : Buffer :=
  let blank := Array.replicate (max 2 n) 0
  let cells := blank.set 0 (m - 1) (by simp [blank])
  ⟨2, cells.set 1 (n - m + 1) (by simp [cells, blank])⟩

/-- Record the live parts at the visit line. A live length of one exits the
outer loop. In the partial fixpoint's `Option` model, both a failed step and
a diverging loop denote `none`. -/
def trace (σ : Nat → Nat) (n : Nat) (b : Buffer) (visitedRev : List (List Nat)) :
    Option (List (List Nat)) := do
  let outputs := b.parts :: visitedRev
  if b.live = 1 then return outputs.reverse
  let next ← advance σ n b
  trace σ n next outputs
partial_fixpoint

/-- The first visit follows the first iteration from the seed. -/
def visits (σ : Nat → Nat) (n m : Nat) : Option (List (List Nat)) := do
  let first ← advance σ n (seed n m)
  trace σ n first []

/-- The live prefix represents exactly one visited composition in the fixed array. -/
def Represents (n : Nat) (b : Buffer) (p : List Nat) : Prop :=
  b.parts = p ∧ b.live = p.length ∧ b.cells.size = max 2 n

private theorem length_le_total {p : List Nat} (positive : ∀ x ∈ p, 0 < x) : p.length ≤ p.sum := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    have := positive x (by simp)
    have := ih (fun y hy => positive y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The first visit fits the allocated array and is the greedy minimum. -/
theorem seed_first (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ b, advance σ n (seed n m) = some b ∧ Represents n b (LexMin.greedy σ n m) := by
  have valid := (LexMin.greedy_minimum σ hpos hmono n m hm hmn).1
  have fits := length_le_total valid.1.2.2.1
  rw [valid.1.2.1] at fits
  have size : (seed n m).cells.size = max 2 n := by simp [seed]
  have total : m - 1 + (n - m + 1) = n := by omega
  have first : m - 1 + 1 = m := by omega
  obtain ⟨b, run, parts, live, cap, _⟩ := advance_refines σ hpos n (m-1) (n-m+1)
    [] (List.replicate (n-2) 0) (by omega) (by omega) (seed n m).cells
    (by simp [total, first, size]; omega) (by
      apply Array.toList_inj.mp
      simp [seed, show max 2 n = (n-2)+2 by omega, List.replicate_succ])
  exact ⟨b, run, by simp [Represents, parts, live, cap, total, first, size]⟩

/-- From any represented composition with a successor, the next step fits in
the same array and represents that successor. -/
theorem advance_next (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} {b : Buffer} {p q : List Nat}
    (rep : Represents n b p) (succ : LexSucc.IsSuccessor σ n m p q) :
    b.live ≠ 1 ∧ ∃ next, advance σ n b = some next ∧ Represents n next q := by
  obtain ⟨parts, live, cap⟩ := rep
  obtain ⟨front, a, z, rfl⟩ : ∃ front a z, p = front ++ [a,z] := by
    cases hr : p.reverse with
    | nil => exact (succ.1.1.1 (by simpa using congrArg List.reverse hr)).elim
    | cons z tail =>
      cases tail with
      | nil =>
        have eq : p = [z] := by simpa using congrArg List.reverse hr
        have zn : z = n := by simpa [eq] using succ.1.1.2.1
        exact (LexSucc.singleton_last σ succ.2.1 (by simpa [eq, zn] using succ.2.2.1)).elim
      | cons a revFront =>
        exact ⟨revFront.reverse, a, z, by simpa [List.append_assoc] using congrArg List.reverse hr⟩
  have nextParts := LexSucc.isSuccessor_unique (LexSucc.greedy_successor σ hpos hmono front succ.1) succ
  have fits := length_le_total succ.2.1.1.2.2.1
  rw [succ.2.1.1.2.1, ← nextParts, List.length_append] at fits
  have hz := succ.1.1.2.2.1 z (by simp)
  have sum := succ.1.1.2.1
  simp only [List.sum_append_nat, List.sum_cons, List.sum_nil] at sum
  have layout : b.cells = (front ++ [a,z] ++ b.cells.toList.drop b.live).toArray := by
    rw [← parts]
    simp [Buffer.parts]
  have live' : b.live = front.length + 2 := by simpa using live
  obtain ⟨next, step, written, len, size, _⟩ := advance_refines σ hpos n a z front
    (b.cells.toList.drop b.live) hz (by omega) b.cells (by omega) layout
  exact ⟨by omega, next, by simpa [← live'] using step, written.trans nextParts,
    by simpa [← nextParts] using len, size.trans cap⟩

/-- Induction on the ordered visits still to come. Every greater admissible
composition occurs in the remaining list, so its head is the immediate successor. -/
theorem trace_suffix (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat}
    (remaining visitedRev : List (List Nat)) {b : Buffer} {p : List Nat} (rep : Represents n b p)
    (valid : ∀ r ∈ p :: remaining, Bounded σ n m r)
    (sorted : (p :: remaining).Pairwise (List.Lex (· < ·)))
    (above : ∀ r, Bounded σ n m r → p < r → r ∈ remaining) :
    trace σ n b visitedRev = some (visitedRev.reverse ++ p :: remaining) := by
  induction remaining generalizing p b visitedRev with
  | nil =>
    have last : p = [n] := by
      by_contra ne
      obtain ⟨q, _, hq⟩ := LexSucc.successor_correct σ hpos (valid p (by simp)) ne
      exact List.not_mem_nil (above q hq.2.1 hq.2.2.1)
    have live : b.live = 1 := by simp [rep.2.1, last]
    rw [trace]
    simp [live, rep.1]
  | cons q rest ih =>
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp sorted
    have pq : p < q := before q (by simp)
    have hq := valid q (by simp)
    have succ : LexSucc.IsSuccessor σ n m p q := by
      refine ⟨valid p (by simp), hq, pq, ?_⟩
      intro r hr pr
      rcases List.mem_cons.mp (above r hr pr) with eq | mem
      · exact Or.inl eq.symm
      · exact Or.inr ((List.pairwise_cons.mp tail).1 r mem)
    obtain ⟨continues, next, step, represents⟩ := advance_next σ hpos hmono rep succ
    have run := ih (p :: visitedRev) represents (fun r hr => valid r (List.mem_cons_of_mem _ hr)) tail (by
      intro r hr qr
      exact (List.mem_cons.mp (above r hr (List.lt_trans pq qr))).resolve_left
        (fun eq => (List.lt_irrefl q) (eq ▸ qr)))
    rw [trace]
    simp [continues, step, rep.1, run, List.append_assoc]

/-- From the two-cell seed, RuleGen halts after exactly the ordered enumeration. -/
theorem visits_exact (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    visits σ n m = some (ircs σ n m) := by
  obtain ⟨first, step, rep⟩ := seed_first σ hpos hmono hm hmn
  obtain ⟨rest, order⟩ := LexMin.greedy_first σ hpos hmono n m hm hmn
  have members := mem_ircs_iff σ hpos n m hm
  have sorted := ircs_pairwise_lex σ hpos n m hm
  rw [order] at members sorted ⊢
  have run := trace_suffix σ hpos hmono rest [] rep (fun r hr => (members r).mp hr) sorted (by
    intro r hr lt
    exact (List.mem_cons.mp ((members r).mpr hr)).resolve_left
      (fun eq => (List.lt_irrefl _) (eq ▸ lt)))
  simpa [visits, step] using run

/-- Theorem 4.7. The result `some output` certifies that the loop terminates.
Its output contains every admissible composition exactly once, in strict
lexicographic order. -/
theorem correct (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ output, visits σ n m = some output ∧
      (∀ p, p ∈ output ↔ Bounded σ n m p) ∧ output.Pairwise (List.Lex (· < ·)) ∧ output.Nodup := by
  exact ⟨_, visits_exact σ hpos hmono hm hmn, mem_ircs_iff σ hpos n m hm,
    ircs_pairwise_lex σ hpos n m hm, ircs_nodup σ hpos n m hm⟩

end Thesis.RuleGen
