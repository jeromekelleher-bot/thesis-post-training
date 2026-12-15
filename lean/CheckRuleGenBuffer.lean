import Thesis.Algorithms.RuleGen
import Lean.Data.Json

open Thesis.RuleGen

-- Replacing the final pair of ones shortens this output. The last physical cell stays 1.
example : advance (fun _ => 1) 5 ⟨5, #[1, 1, 1, 1, 1]⟩ = some ⟨4, #[1, 1, 1, 2, 1]⟩ := by decide
example : advance id 1 ⟨2, #[0, 1]⟩ = some ⟨1, #[1, 1]⟩ := by decide
example : advance id 1 ⟨1, #[1, 1]⟩ = none := by decide
example : advance id 2 ⟨3, #[1, 1]⟩ = none := by decide
example : fill id 1 1 1 0 #[9, 9] = none := by decide  -- insufficient fuel
example : fill id 2 1 1 0 #[9] = none := by decide     -- insufficient capacity

def main : IO Unit := do
  let cases : List (String × (Nat → Nat) × Nat) :=
    [("all", fun _ => 1, 10), ("ascending", id, 25), ("distinct", (· + 1), 25)]
  for (name, σ, limit) in cases do
    for n in [1:limit+1] do
      for m in [1:n+1] do
        let mut b : Buffer := ⟨2, #[m-1, n-m+1] ++ Array.replicate (n-2) (n+1)⟩
        for _ in [: (Thesis.IRC.ircs σ n m).length] do
          let some next := advance σ n b | throw (IO.userError "step failed before expected visit")
          IO.println (Lean.Json.arr #[Lean.toJson name, Lean.toJson n, Lean.toJson m,
            Lean.toJson next.live, Lean.toJson next.cells]).compress
          b := next
        if b.live != 1 then throw (IO.userError "final visit has multiple parts")
