import Thesis.Algorithms.Tabulate
import Lean.Data.Json

open Thesis.Tabulate

def main : IO Unit := do
  let cases : List (String × (Nat → Nat)) := [
    ("all", fun _ => 1), ("ascending", id), ("distinct", (· + 1)), ("distance2", (· + 2)),
    ("alladi", fun x => x + 6 + (if x % 2 = 0 then 1 else 0)),
    ("gap", fun x => if x = 1 then 10 else 1)]
  for (name, σ) in cases do
    for N in [0, 1, 12, 50] do
      let some t := tabulate σ N | throw (IO.userError "missing table dependency")
      let mut cells := #[]
      for n in [1:N+1] do
        let row := (List.range n).map (fun j => cell? t n (j + 1))
        cells := cells.push row
      let outside := [cell? t 0 1, cell? t N 0, cell? t N (N+1), cell? t (N+1) 1]
      IO.println (Lean.Json.arr #[Lean.toJson name, Lean.toJson N, Lean.toJson (t.map Array.size),
        Lean.toJson cells, Lean.toJson outside]).compress
