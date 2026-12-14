module

public import Std

@[expose] public section

namespace Thesis

/-- Adjacent parts are in the order specified by the restriction function. -/
def Adjacent (σ : Nat → Nat) : List Nat → Prop
  | a :: b :: rest => σ a ≤ b ∧ Adjacent σ (b :: rest)
  | _ => True

def IsIRC (σ : Nat → Nat) (n : Nat) (parts : List Nat) : Prop :=
  parts ≠ [] ∧ parts.sum = n ∧ (∀ x ∈ parts, 0 < x) ∧ Adjacent σ parts

/-- A feasible initial part has a possibly empty tail. -/
def Feasible (σ : Nat → Nat) (n x : Nat) : Prop :=
  ∃ tail, IsIRC σ n (x :: tail)

theorem feasible_initial_parts (σ : Nat → Nat) (hσ : ∀ x, 0 < x → 0 < σ x)
    {n x : Nat} (_hn : 0 < n) (hx : 0 < x) :
    Feasible σ n x ↔ x + σ x ≤ n ∨ x = n := by
  constructor
  · rintro ⟨tail, _, hsum, _, hadj⟩
    cases tail with
    | nil => exact Or.inr (by simpa using hsum)
    | cons y ys =>
      have hxy : σ x ≤ y := hadj.1
      simp only [List.sum_cons] at hsum
      omega
  · rintro (hle | rfl)
    · have hs := hσ x hx
      have htail : 0 < n - x := by omega
      refine ⟨[n - x], ?_⟩
      simp [IsIRC, Adjacent, hx, htail]
      omega
    · exact ⟨[], by simp [IsIRC, Adjacent, hx]⟩

end Thesis
