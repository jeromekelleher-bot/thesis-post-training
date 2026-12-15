module

public import Std

@[expose] public section

namespace Thesis

/-- Adjacent parts are in the order specified by the restriction function. -/
def Adjacent (σ : Nat → Nat) : List Nat → Prop
  | a :: b :: rest => σ a ≤ b ∧ Adjacent σ (b :: rest)
  | _ => True

instance adjacentDecidable (σ : Nat → Nat) (l : List Nat) :
    Decidable (Adjacent σ l) :=
  match l with
  | [] | [_] => isTrue trivial
  | x :: y :: rest =>
    letI := adjacentDecidable σ (y :: rest)
    inferInstanceAs (Decidable (σ x ≤ y ∧ Adjacent σ (y :: rest)))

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

/-- Positive first parts suffice even for restrictions which may take the value zero. -/
theorem feasible_general (σ : Nat → Nat) {n x : Nat} (hx : 0 < x) :
    Feasible σ n x ↔ x + σ x ≤ n ∨ x = n := by
  constructor
  · rintro ⟨tail, _, hs, _, ha⟩
    cases tail with
    | nil => exact Or.inr (by simpa using hs)
    | cons y ys =>
      have := ha.1
      simp only [List.sum_cons] at hs
      exact Or.inl (by omega)
  · intro h
    by_cases he : x = n
    · exact ⟨[], by simp [IsIRC, Adjacent, he, he ▸ hx]⟩
    · have hle := h.resolve_right he
      have hp : 0 < n - x := by omega
      exact ⟨[n-x], by simp [IsIRC, Adjacent, hx, hp]; omega⟩

end Thesis
