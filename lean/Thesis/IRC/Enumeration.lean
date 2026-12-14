module

public import Thesis.IRC.Bijection
public import Mathlib.Data.List.Lex

@[expose] public section

namespace Thesis.IRC

/-- All IRCs of `n` with first part at least `m`, in lexicographic order. -/
def ircs (σ : Nat → Nat) (n m : Nat) : List (List Nat) :=
  if _h : 0 < m ∧ m < n then
    (ircs σ (n - m) (σ m)).map (m :: ·) ++ ircs σ n (m + 1)
  else if 0 < m ∧ m = n then [[n]]
  else []
termination_by (n, n - m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-- The first part of a list of naturals is at most its sum. -/
theorem headD_le_sum (l : List Nat) : l.headD 0 ≤ l.sum := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons x t =>
    show x ≤ (x :: t).sum
    rw [List.sum_cons]
    exact Nat.le_add_right _ _

theorem bounded_le (σ : Nat → Nat) {n m : Nat} {l : List Nat}
    (h : Bounded σ n m l) : m ≤ n := by
  have hsum : l.sum = n := h.1.2.1
  have hhead : m ≤ l.headD 0 := h.2
  have := headD_le_sum l
  omega

theorem bounded_self_iff (σ : Nat → Nat) {n : Nat} (hn : 0 < n) (l : List Nat) :
    Bounded σ n n l ↔ l = [n] := by
  constructor
  · rintro ⟨⟨hne, hsum, hpos, _⟩, hhead⟩
    cases l with
    | nil => exact absurd rfl hne
    | cons x t =>
      simp only [List.headD_cons] at hhead
      rw [List.sum_cons] at hsum
      cases t with
      | nil =>
        simp only [List.sum_nil] at hsum
        have hx : x = n := by omega
        rw [hx]
      | cons y ys =>
        have hy : 0 < y := hpos y (by simp)
        rw [List.sum_cons] at hsum
        omega
  · rintro rfl
    exact bounded_singleton σ hn

theorem bounded_split (σ : Nat → Nat) {n m : Nat} (hm : 0 < m) (hmn : m < n)
    (l : List Nat) :
    Bounded σ n m l ↔
      (∃ t, Bounded σ (n - m) (σ m) t ∧ m :: t = l) ∨ Bounded σ n (m + 1) l := by
  constructor
  · intro h
    cases l with
    | nil => exact absurd rfl h.1.1
    | cons x t =>
      have hhead : m ≤ x := by simpa using h.2
      by_cases hx : x = m
      · subst x
        exact Or.inl ⟨t, (cons_iff σ hm hmn t).mp ⟨h.1, Nat.le_refl m⟩, rfl⟩
      · refine Or.inr ⟨h.1, ?_⟩
        show m + 1 ≤ x
        omega
  · rintro (⟨t, ht, rfl⟩ | h)
    · exact (cons_iff σ hm hmn t).mpr ht
    · exact ⟨h.1, Nat.le_trans (Nat.le_succ m) h.2⟩

theorem mem_ircs_iff (σ : Nat → Nat) (hσ : ∀ a, 0 < a → 0 < σ a)
    (n m : Nat) (hm : 0 < m) (l : List Nat) :
    l ∈ ircs σ n m ↔ Bounded σ n m l := by
  rw [ircs]
  split
  · rename_i h
    rw [List.mem_append, List.mem_map, bounded_split σ hm h.2]
    have ih1 : ∀ t, t ∈ ircs σ (n - m) (σ m) ↔ Bounded σ (n - m) (σ m) t :=
      fun t => mem_ircs_iff σ hσ (n - m) (σ m) (hσ m hm) t
    have ih2 : l ∈ ircs σ n (m + 1) ↔ Bounded σ n (m + 1) l :=
      mem_ircs_iff σ hσ n (m + 1) (Nat.succ_pos m) l
    simp only [ih1, ih2]
  · rename_i h
    split
    · rename_i h'
      obtain ⟨_, rfl⟩ := h'
      rw [List.mem_singleton, bounded_self_iff σ hm]
    · rename_i h'
      simp only [List.not_mem_nil, false_iff]
      intro hb
      have := bounded_le σ hb
      omega
termination_by (n, n - m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-- The output is strictly increasing in the lexicographic order. -/
theorem ircs_pairwise_lex (σ : Nat → Nat) (hσ : ∀ a, 0 < a → 0 < σ a)
    (n m : Nat) (hm : 0 < m) :
    (ircs σ n m).Pairwise (List.Lex (· < ·)) := by
  rw [ircs]
  split
  · rename_i h
    rw [List.pairwise_append, List.pairwise_map]
    refine ⟨?_, ircs_pairwise_lex σ hσ n (m + 1) (Nat.succ_pos m), ?_⟩
    · exact (ircs_pairwise_lex σ hσ (n - m) (σ m) (hσ m hm)).imp
        (fun hab => List.Lex.cons hab)
    · intro a ha b hb
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
      have hb' := (mem_ircs_iff σ hσ n (m + 1) (Nat.succ_pos m) b).mp hb
      cases b with
      | nil => exact absurd rfl hb'.1.1
      | cons x xs =>
        have hx : m + 1 ≤ x := by simpa using hb'.2
        exact List.Lex.rel (show m < x by omega)
  · split
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
termination_by (n, n - m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

theorem ircs_nodup (σ : Nat → Nat) (hσ : ∀ a, 0 < a → 0 < σ a)
    (n m : Nat) (hm : 0 < m) :
    (ircs σ n m).Nodup :=
  (ircs_pairwise_lex σ hσ n m hm).imp fun {a b} hab => ne_of_lt (show a < b from hab)

end Thesis.IRC
