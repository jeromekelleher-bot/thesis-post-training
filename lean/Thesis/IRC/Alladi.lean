module

public import Thesis.IRC.Basic
public import Mathlib.Combinatorics.Enumerative.Composition

@[expose] public section

namespace Thesis.Alladi

/-- A gap of at least six, strict after an even part. -/
def gap (x : Nat) := x + 6 + (if x % 2 = 0 then 1 else 0)

/-- The table's C(n,m), before excluding part 2. -/
def rows (n m : Nat) : Finset (Composition n) :=
  Finset.univ.filter fun c => Adjacent gap c.blocks ∧ m ≤ c.blocks.headD 0

theorem mem_rows_iff {n m : Nat} (hn : 0 < n) (c : Composition n) :
    c ∈ rows n m ↔ IsIRC gap n c.blocks ∧ m ≤ c.blocks.headD 0 := by
  simp only [rows, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, hm⟩
    refine ⟨⟨?_, c.blocks_sum, fun _ h => c.blocks_pos h, ha⟩, hm⟩
    intro he
    have hs := c.blocks_sum
    simp [he] at hs
    omega
  · rintro ⟨⟨_, _, _, ha⟩, hm⟩
    exact ⟨ha, hm⟩

def withoutTwo (n : Nat) : Finset (Composition n) :=
  (rows n 1).filter fun c => 2 ∉ c.blocks

private theorem large_parts {a : Nat} (rest : List Nat) (ha : 2 < a)
    (h : Adjacent gap (a :: rest)) : 2 ∉ a :: rest := by
  cases rest with
  | nil => simp [Nat.ne_of_lt ha]
  | cons b bs =>
    have hab : gap a ≤ b := h.1
    have hb : 2 < b := by unfold gap at hab; omega
    simp [Nat.ne_of_lt ha, large_parts bs hb h.2]

private theorem two_iff_head {parts : List Nat} (h : Adjacent gap parts) :
    2 ∈ parts ↔ parts.headD 0 = 2 := by
  cases parts with
  | nil => decide
  | cons a rest =>
    cases rest with
    | nil => simp [eq_comm]
    | cons b bs =>
      have hab : gap a ≤ b := h.1
      have hb : 2 < b := by unfold gap at hab; omega
      simp [large_parts bs hb h.2, eq_comm]

private theorem nested (n : Nat) {a b : Nat} (hab : a ≤ b) : rows n b ⊆ rows n a := by
  intro c hc
  simp only [rows, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact ⟨hc.1, hab.trans hc.2⟩

/-- Partition the admissible rows into first part 1 and first part at least 3. -/
theorem repaired_count (n : Nat) :
    ((withoutTwo n).card : Int) =
      ((rows n 1).card : Int) - (rows n 2).card + (rows n 3).card := by
  have hset : withoutTwo n = (rows n 1 \ rows n 2) ∪ rows n 3 := by
    ext c
    simp only [withoutTwo, rows, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_sdiff]
    by_cases ha : Adjacent gap c.blocks
    · simp only [ha, true_and, two_iff_head ha]
      omega
    · simp [ha]
  have hd : Disjoint (rows n 1 \ rows n 2) (rows n 3) := by
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_sdiff.mp hx).2 (nested n (by decide : 2 ≤ 3) hy)
  have hsub := nested n (by decide : 1 ≤ 2)
  rw [hset, Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hsub]
  have := Finset.card_le_card hsub
  omega

/-- The printed expression is negative at n=1, although [1] is admissible. -/
theorem printed_counterexample :
    ((rows 1 2).card : Int) - (rows 1 1).card + (rows 1 3).card = -1 ∧
    (withoutTwo 1).card = 1 := by
  have hu : (Finset.univ : Finset (Composition 1)) = {Composition.ones 1} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Composition.eq_ones_iff.mpr
    intro i hi
    have := c.blocks_pos hi
    have := c.blocks_le hi
    omega
  simp only [withoutTwo, rows, hu]
  decide

end Thesis.Alladi
