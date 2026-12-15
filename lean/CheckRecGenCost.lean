import Thesis.Algorithms.RecGenCost
import Lean.Data.Json

open Thesis

private def encode : RecGen.Event → Lean.Json
  | .enter => "enter"
  | .passed => "passed"
  | .failed => "failed"
  | .visit row => Lean.toJson row

def main : IO Unit := do
  let cases : List (String × (Nat → Nat) × Nat) := [
    ("unrestricted", fun _ => 1, 11), ("ascending", id, 25),
    ("distinct", (· + 1), 25), ("alladi", fun x => x + 6 + (if x % 2 = 0 then 1 else 0), 25),
    ("gap", fun x => if x = 1 then 10 else 1, 25)]
  for (name, σ, limit) in cases do
    for n in [1:limit+1] do
      for m in [1:n+1] do
        let some log := RecGen.trace σ n m | throw (IO.userError "RecGen exhausted its array")
        IO.println (Lean.Json.arr #[Lean.toJson name, Lean.toJson n, Lean.toJson m,
          Lean.toJson (IRC.counter σ n m), Lean.toJson (log.map encode)]).compress
