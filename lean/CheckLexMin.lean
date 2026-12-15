import Thesis.Algorithms.LexMin
import Lean.Data.Json

open Thesis.LexMin

def main : IO Unit := do
  let cases : List (String × (Nat → Nat)) := [
    ("all", fun _ => 1), ("ascending", id), ("distinct", (· + 1)),
    ("distance2", (· + 2)), ("alladi", fun x => x + 6 + (if x % 2 = 0 then 1 else 0)),
    ("bump", fun x => x + 1 + (if x = 3 ∨ x = 4 then 10 else 0))]
  for (name, σ) in cases do
    for n in [1:26] do
      for m in [1:n+1] do
        let reference := if n ≤ 13 then minimum? σ n m else none
        IO.println (Lean.Json.arr #[Lean.toJson name, Lean.toJson n, Lean.toJson m,
          Lean.toJson (greedy σ n m), Lean.toJson (run σ n m), Lean.toJson reference]).compress
