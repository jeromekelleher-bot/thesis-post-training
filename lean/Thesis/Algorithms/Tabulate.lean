module

public import Thesis.IRC.Counting

@[expose] public section

namespace Thesis.Tabulate

open Thesis.IRC

/-- Row n lives at index n−1. Its columns are appended in order n, …, 1. -/
abbrev Table := Array (Array Nat)

/-- Read a thesis cell using its one-based mathematical coordinates. -/
def cell? (t : Table) (n m : Nat) : Option Nat := do
  if 0 < m ∧ m ≤ n then
    let row ← t[n - 1]?
    row[n - m]?
  else none

/-- Given the already written suffix, append columns m, …, 1.
A failed lookup propagates, so successful execution certifies every read. -/
def fill (σ : Nat → Nat) (n : Nat) (previous : Table) : Nat → Array Nat → Option (Array Nat)
  | 0, row => some row
  | m + 1, row => do
    let right ← row[n - (m + 2)]?
    let value ← if m + 1 + σ (m + 1) ≤ n then do
      let left ← cell? previous (n - (m + 1)) (σ (m + 1))
      pure (left + right)
    else pure right
    fill σ n previous m (row.push value)

/-- Build rows 1 through N. Each row starts with the diagonal assignment. -/
def tabulate (σ : Nat → Nat) : Nat → Option Table
  | 0 => some #[]
  | n + 1 => do
    let previous ← tabulate σ n
    let row ← fill σ (n + 1) previous n #[1]
    pure (previous.push row)

/-- Columns lo through n have been filled. Column n is at offset 0 and
column lo is at offset n−lo, with each entry equal to its Chapter 3 count. -/
def Suffix (σ : Nat → Nat) (n lo : Nat) (row : Array Nat) : Prop :=
  row.size = n + 1 - lo ∧
    ∀ j, lo ≤ j → j ≤ n → row[n - j]? = some (C σ n j)

theorem fill_correct (σ : Nat → Nat) (hσ : ∀ m, 0 < m → 0 < σ m)
    (n : Nat) (previous : Table)
    (prior : ∀ j k, 0 < k → k ≤ j → j < n → cell? previous j k = some (C σ j k))
    (m : Nat) (row : Array Nat) (hm : m < n) (hr : Suffix σ n (m + 1) row) :
    ∃ out, fill σ n previous m row = some out ∧ Suffix σ n 1 out := by
  induction m generalizing row with
  | zero => exact ⟨row, by simp [fill], hr⟩
  | succ m ih =>
    obtain ⟨hsz, hget⟩ := hr
    have hmn : m + 1 < n := hm
    have hrow : row[n - (m + 2)]? = some (C σ n (m + 2)) :=
      hget (m + 2) (by omega) (by omega)
    have hC : C σ n (m + 1) = C σ (n - (m + 1)) (σ (m + 1)) + C σ n (m + 2) :=
      C_two_term σ hσ n (m + 1) (by omega) hmn
    have hnext : ∀ v, v = C σ n (m + 1) → Suffix σ n (m + 1) (row.push v) := by
      intro v hv
      refine ⟨by simp [hsz]; omega, ?_⟩
      intro j hj1 hj2
      rw [Array.getElem?_push]
      by_cases hj : j = m + 1
      · subst hj
        have h : n - (m + 1) = row.size := by omega
        rw [ite_eq_left h, hv]
      · have h : n - j ≠ row.size := by omega
        rw [ite_eq_right h]
        exact hget j (by omega) hj2
    by_cases hc : m + 1 + σ (m + 1) ≤ n
    · have hcell := prior (n - (m + 1)) (σ (m + 1)) (hσ _ (by omega)) (by omega) (by omega)
      obtain ⟨out, ho, hs⟩ := ih (row.push (C σ (n - (m + 1)) (σ (m + 1)) + C σ n (m + 2))) (by omega) (hnext _ hC.symm)
      refine ⟨out, ?_, hs⟩
      simp [fill, hrow, hc, hcell, ho]
    · have h0 : C σ (n - (m + 1)) (σ (m + 1)) = 0 := C_above σ _ _ (by omega)
      have hC' : C σ n (m + 1) = C σ n (m + 2) := by
        rw [hC, h0]; simp
      obtain ⟨out, ho, hs⟩ := ih (row.push (C σ n (m + 2))) (by omega) (hnext _ hC'.symm)
      refine ⟨out, ?_, hs⟩
      simp [fill, hrow, hc, ho]

/-- Every completed table has precisely N rows of lengths 1 through N.
Every mathematical cell in that triangle contains the Chapter 3 count. -/
theorem tabulate_correct (σ : Nat → Nat) (hσ : ∀ m, 0 < m → 0 < σ m) (N : Nat) :
    ∃ t, tabulate σ N = some t ∧ t.size = N ∧
      (∀ n, 0 < n → n ≤ N → ∃ row, t[n - 1]? = some row ∧ row.size = n) ∧
      ∀ n m, 0 < m → m ≤ n → n ≤ N → cell? t n m = some (C σ n m) := by
  induction N with
  | zero =>
    refine ⟨#[], rfl, rfl, ?_, ?_⟩
    · intro n hn hN
      omega
    · intro n m hm hmn hN
      omega
  | succ N ih =>
    obtain ⟨t, ht, hsize, hshape, hcells⟩ := ih
    have diag : Suffix σ (N + 1) (N + 1) #[1] := by
      constructor
      · simp
      · intro j hj hN
        obtain rfl : j = N + 1 := by omega
        simp [C_diagonal σ (N+1) (by omega)]
    obtain ⟨row, hfill, hrow, hval⟩ := fill_correct σ hσ (N+1) t
      (fun j k hk hkj hj => hcells j k hk hkj (by omega)) N #[1] (by omega) diag
    refine ⟨t.push row, by simp [tabulate, ht, hfill], by simp [hsize], ?_, ?_⟩
    · intro n hn hN
      by_cases h : n = N + 1
      · subst n
        exact ⟨row, by simp [← hsize], by omega⟩
      · simpa [Array.getElem?_push, show n - 1 ≠ t.size by omega] using hshape n hn (by omega)
    · intro n m hm hmn hN
      by_cases h : n = N + 1
      · subst n
        have last : (t.push row)[N]? = some row := by rw [← hsize, Array.getElem?_push_size]
        simpa [cell?, hm, hmn, last] using hval m hm hmn
      · simpa [cell?, hm, hmn, Array.getElem?_push, show n - 1 ≠ t.size by omega] using
          hcells n m hm hmn (by omega)

/-- The table stores only positive columns on or below the diagonal. -/
theorem cell_outside (t : Table) (n m : Nat) (h : m = 0 ∨ n < m ∨ t.size < n) :
    cell? t n m = none := by
  unfold cell?
  split
  · rename_i inside
    have missing : t[n - 1]? = none := Array.getElem?_eq_none (by omega)
    simp [missing]
  · rfl

end Thesis.Tabulate
