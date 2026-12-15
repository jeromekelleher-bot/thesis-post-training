module

public import Thesis.IRC.Enumeration
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace Thesis.IRC

/-- Cardinality of the enumeration. For positive minimum part and positive restrictions,
`C_eq_card` identifies this with the cardinality of the set specified by `Bounded`. -/
def C (σ : Nat → Nat) (n m : Nat) : Nat :=
  (ircs σ n m).toFinset.card

/-- Evaluate the recurrence on natural numbers without allocating compositions. -/
def counter (σ : Nat → Nat) (n m : Nat) : Nat :=
  if _h : 0 < m ∧ m < n then
    counter σ (n - m) (σ m) + counter σ n (m + 1)
  else if 0 < m ∧ m = n then
    1
  else
    0
termination_by (n, n - m)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

theorem length_ircs (σ : Nat → Nat) (n m : Nat) :
    (ircs σ n m).length = counter σ n m := by
  rw [ircs, counter]
  by_cases h : 0 < m ∧ m < n
  · simp only [dite_eq_left h]
    rw [List.length_append, List.length_map,
      length_ircs σ (n - m) (σ m), length_ircs σ n (m + 1)]
  · simp only [dite_eq_right h]
    by_cases h' : 0 < m ∧ m = n
    · simp only [ite_eq_left h', List.length_cons, List.length_nil]
    · simp only [ite_eq_right h', List.length_nil]
termination_by (n, n - m)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

theorem counter_eq_C (σ : Nat → Nat) (hσ : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) : counter σ n m = C σ n m := by
  unfold C
  rw [List.card_toFinset, (ircs_nodup σ hσ n m hm).dedup, length_ircs]

theorem C_two_term (σ : Nat → Nat) (hσ : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) (hmn : m < n) :
    C σ n m = C σ (n - m) (σ m) + C σ n (m + 1) := by
  rw [← counter_eq_C σ hσ n m hm,
    ← counter_eq_C σ hσ (n - m) (σ m) (hσ m hm),
    ← counter_eq_C σ hσ n (m + 1) (Nat.succ_pos m)]
  rw [counter]
  rw [dite_eq_left (show 0 < m ∧ m < n from ⟨hm, hmn⟩)]

theorem C_diagonal (σ : Nat → Nat) (n : Nat) (hn : 0 < n) :
    C σ n n = 1 := by
  unfold C
  rw [ircs, dite_eq_right (show ¬(0 < n ∧ n < n) by omega),
    ite_eq_left (show 0 < n ∧ n = n from ⟨hn, rfl⟩)]
  simp

theorem C_above (σ : Nat → Nat) (n m : Nat) (hmn : m > n) :
    C σ n m = 0 := by
  unfold C
  rw [ircs, dite_eq_right (show ¬(0 < m ∧ m < n) by omega),
    ite_eq_right (show ¬(0 < m ∧ m = n) by omega)]
  simp

theorem C_sum (σ : Nat → Nat) (hσ : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n) :
    C σ n m = 1 + ∑ x ∈ Finset.Ico m n,
      if x + σ x ≤ n then C σ (n - x) (σ x) else 0 := by
  by_cases h : m < n
  · have hf : (if m + σ m ≤ n then C σ (n - m) (σ m) else 0)
        = C σ (n - m) (σ m) := by
      split
      · rfl
      · exact (C_above σ (n - m) (σ m) (by omega)).symm
    rw [C_two_term σ hσ n m hm h,
      C_sum σ hσ n (m + 1) (Nat.succ_pos m) (Nat.succ_le_of_lt h),
      Finset.sum_eq_sum_Ico_succ_bot h, hf]
    omega
  · have e : m = n := by omega
    subst e
    rw [C_diagonal σ m hm, Finset.Ico_self, Finset.sum_empty, Nat.add_zero]
termination_by n - m
decreasing_by omega

theorem C_eq_card (σ : Nat → Nat) (hσ : ∀ x, 0 < x → 0 < σ x) (n m : Nat) (hm : 0 < m)
    (S : Finset (List Nat)) (hS : ∀ l, l ∈ S ↔ Bounded σ n m l) :
    C σ n m = S.card := by
  unfold C
  congr 1
  ext l
  simp [hS, mem_ircs_iff σ hσ n m hm]

end Thesis.IRC
