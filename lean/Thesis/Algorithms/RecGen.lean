module

public import Thesis.IRC.Enumeration

@[expose] public section

namespace Thesis.RecGen

open Thesis.IRC

/-- Unrolled control flow of the listing. A branch writes, calls at the next index,
then resumes the while loop at the original index. -/
inductive Step where
  | visit (n : Nat)
  | branch (m : Nat) (body next : Step)

def program (σ : Nat → Nat) (n m : Nat) : Step :=
  if h : 0 < m ∧ m < n ∧ m + σ m ≤ n then
    .branch m (program σ (n - m) (σ m)) (program σ n (m + 1))
  else
    .visit n
termination_by (n, n - m)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

/-- The cursor splits the shared array into the live prefix and writable cells.
The caller receives every cell modified by the recursive call. Exhausted storage fails. -/
def run : Step → List Nat → List Nat → Option (List Nat × List (List Nat))
  | .visit n, pre, slots =>
    match slots with
    | [] => none
    | _ :: tail => some (n :: tail, [pre ++ [n]])
  | .branch m body next, pre, slots =>
    match slots with
    | [] => none
    | _ :: tail =>
      match run body (pre ++ [m]) tail with
      | none => none
      | some (returned, first) =>
        match run next pre (m :: returned) with
        | none => none
        | some (buffer, second) => some (buffer, first ++ second)

theorem recgen_ircs_branch (σ : Nat → Nat) (n m : Nat) (h : 0 < m ∧ m < n) :
    ircs σ n m =
      (ircs σ (n - m) (σ m)).map (m :: ·) ++ ircs σ n (m + 1) := by
  rw [ircs]
  simp [h.1, h.2]

theorem recgen_ircs_empty (σ : Nat → Nat) (n m : Nat) (h : n < m) :
    ircs σ n m = [] := by
  rw [ircs]
  simp [show ¬(0 < m ∧ m < n) by omega, show ¬(0 < m ∧ m = n) by omega]

theorem recgen_ircs_stop (σ : Nat → Nat)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n)
    (h : ¬(0 < m ∧ m < n ∧ m + σ m ≤ n)) :
    ircs σ n m = [[n]] := by
  by_cases hlt : m < n
  · have hs : n - m < σ m := by omega
    have hstep : σ m ≤ σ (m + 1) := hmono m (m + 1) hm (by omega)
    have ih : ircs σ n (m + 1) = [[n]] :=
      recgen_ircs_stop σ hmono n (m + 1) (by omega) (by omega) (by omega)
    rw [recgen_ircs_branch σ n m ⟨hm, hlt⟩]
    simp [recgen_ircs_empty σ (n - m) (σ m) hs, ih]
  · have heq : m = n := by omega
    subst n
    rw [ircs]
    simp [hm]
termination_by n - m

theorem run_correct (σ : Nat → Nat)
    (hpos : ∀ k, 0 < k → 0 < σ k)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (n m : Nat) (pre slots : List Nat)
    (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (hlen : n ≤ slots.length) :
    ∃ out,
      run (program σ n m) pre slots =
        some (out, (ircs σ n m).map (pre ++ ·)) ∧
      out.length = slots.length := by
  cases slots with
  | nil =>
    simp at hlen
    omega
  | cons a tail =>
    rw [program]
    split
    · rename_i h
      have hlt : m < n := h.2.1
      have hfit : m + σ m ≤ n := h.2.2
      have hlen' : n ≤ tail.length + 1 := by simpa using hlen
      obtain ⟨returned, hbody, hbodylen⟩ :=
        run_correct σ hpos hmono (n - m) (σ m) (pre ++ [m]) tail
          (by omega) (hpos m hm) (by omega) (by omega)
      obtain ⟨out, hnext, houtlen⟩ :=
        run_correct σ hpos hmono n (m + 1) pre (m :: returned)
          hn (by omega) (by omega) (by simp only [List.length_cons]; omega)
      refine ⟨out, ?_, ?_⟩
      · simp only [run, hbody, hnext]
        rw [recgen_ircs_branch σ n m ⟨hm, hlt⟩]
        simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
      · simpa [hbodylen] using houtlen
    · rename_i h
      refine ⟨n :: tail, ?_, by simp⟩
      rw [recgen_ircs_stop σ hmono n m hm hmn h]
      simp [run]
termination_by (n, n - m)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

/-- One-based initial cursor, backed by exactly n cells. -/
def visits (σ : Nat → Nat) (n m : Nat) : Option (List (List Nat)) :=
  (run (program σ n m) [] (List.replicate n 0)).map Prod.snd

theorem visits_exact (σ : Nat → Nat) (hpos : ∀ k, 0 < k → 0 < σ k)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    visits σ n m = some (ircs σ n m) := by
  obtain ⟨_, hrun, _⟩ := run_correct σ hpos hmono n m [] (List.replicate n 0)
    (by omega) hm hmn (by simp)
  simp [visits, hrun]

/-- RecGen halts within its array, visits precisely the admissible compositions,
and visits each once in strictly increasing lexicographic order. -/
theorem correct (σ : Nat → Nat) (hpos : ∀ k, 0 < k → 0 < σ k)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ output, visits σ n m = some output ∧
      (∀ l, l ∈ output ↔ Bounded σ n m l) ∧
      output.Pairwise (List.Lex (· < ·)) ∧ output.Nodup :=
  ⟨_, visits_exact σ hpos hmono hm hmn, mem_ircs_iff σ hpos n m hm,
    ircs_pairwise_lex σ hpos n m hm, ircs_nodup σ hpos n m hm⟩

end Thesis.RecGen
