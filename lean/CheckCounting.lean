import Thesis.IRC.Counting
import Thesis.Algorithms.RecGen
import Lean.Data.Json

open Thesis

-- The child sees a nonempty prefix. Its write remains in the array when the
-- caller overwrites its own cell and visits a shorter prefix.
example : RecGen.runArray (.branch 2 (.visit 3) (.visit 5)) 1 #[8, 71, 72] =
    some (#[8, 5, 3], [[8, 2, 3], [8, 5]]) := by decide

example : RecGen.runArray (.branch 2 (.visit 3) (.visit 5)) 1 #[8, 71] = none := by decide

/-- Share only integer outputs and a restriction name with the independent checker. -/
def main : IO Unit := do
  let restrictions : List (String × (Nat → Nat)) := [
    ("all", fun _ => 1), ("ascending", id), ("distinct", (· + 1)),
    ("alladi", fun x => x + 6 + (if x % 2 = 0 then 1 else 0)),
    ("gap", fun x => if x = 1 then 10 else 1)]
  for (name, σ) in restrictions do
    for n in [1:12] do
      for m in [1:n+2] do
        let count := IRC.counter σ n m
        let visits := if m ≤ n then RecGen.visits σ n m else none
        IO.println (Lean.Json.arr #[Lean.toJson name, Lean.toJson n, Lean.toJson m,
          Lean.toJson count, Lean.toJson visits]).compress
