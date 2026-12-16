import Thesis.Algorithms.RuleGenCorrect
import Lean.Data.Json

open Thesis.RuleGen

-- Replacing the final pair of ones shortens this output. The last physical cell stays 1.
example : advance (fun _ => 1) 5 ⟨5, #[1, 1, 1, 1, 1]⟩ = some ⟨4, #[1, 1, 1, 2, 1]⟩ := by decide
example : advance id 1 ⟨2, #[0, 1]⟩ = some ⟨1, #[1, 1]⟩ := by decide
example : advance id 1 ⟨1, #[1, 1]⟩ = none := by decide
example : advance id 2 ⟨3, #[1, 1]⟩ = none := by decide
example : fill id 1 1 1 0 #[9, 9] = none := by decide  -- insufficient fuel
example : fill id 2 1 1 0 #[9] = none := by decide     -- insufficient capacity

-- Visited states 5, 6, 8, 10, 11 of fig-alg-rule-gen-arraystates
-- (thesis/arraystates/rule-irc.tex). The seed's unwritten third cell is arbitrary.
private def figureStep := advance (· + 1) 7

example : figureStep ⟨2, #[0, 7, 99]⟩ = some ⟨3, #[1, 2, 4]⟩ := by decide
example : figureStep ⟨3, #[1, 2, 4]⟩ = some ⟨2, #[1, 6, 4]⟩ := by decide
example : figureStep ⟨2, #[1, 6, 4]⟩ = some ⟨2, #[2, 5, 4]⟩ := by decide
example : figureStep ⟨2, #[2, 5, 4]⟩ = some ⟨2, #[3, 4, 4]⟩ := by decide
example : figureStep ⟨2, #[3, 4, 4]⟩ = some ⟨1, #[7, 4, 4]⟩ := by decide
example : figureStep ⟨1, #[7, 4, 4]⟩ = none := by decide

def main : IO Unit := do
  let cases : List (String × (Nat → Nat) × Nat) :=
    [("all", fun _ => 1, 10), ("ascending", id, 25), ("distinct", (· + 1), 25)]
  for (name, σ, limit) in cases do
    for n in [1:limit+1] do
      for m in [1:n+1] do
        -- The first two cells match the listing. Spare cells hold n+1 so an
        -- unintended write beyond the live prefix is visible to the checker.
        let mut b : Buffer := ⟨2, #[m-1, n-m+1] ++ Array.replicate (n-2) (n+1)⟩
        let initial := seed n m
        unless initial.live == b.live && initial.parts == b.parts && initial.cells.size == b.cells.size do
          throw (IO.userError s!"initial buffer mismatch for n={n}, m={m}")
        let mut seen : List (List Nat) := []
        -- Test timeout independent of the enumerator, allowing up to 2048 visits per input.
        for count in [:2049] do
          let some next := advance σ n b | do
            if b.parts != [n] || b.live != 1 then throw (IO.userError "step failed before final [n]")
            break
          if count == 2048 then throw (IO.userError "visit budget exhausted before halting")
          IO.println (Lean.Json.arr #[Lean.toJson name, Lean.toJson n, Lean.toJson m,
            Lean.toJson next.live, Lean.toJson next.cells]).compress
          seen := next.parts :: seen
          b := next
        unless visits σ n m == some seen.reverse do
          throw (IO.userError s!"full RuleGen trace mismatch for {name}, n={n}, m={m}")
