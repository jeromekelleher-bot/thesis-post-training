import Thesis.Generation.LexSucc
import Lean.Data.Json

open Thesis.LexSucc

-- Part 2 blocks a tail, but part 3 admits a following 1.
private def gapAtTwo (x : Nat) := if x = 2 then 10 else 1

def main : IO Unit := do
  unless successor? gapAtTwo [1,3] == some [3,1] && Thesis.LexMin.greedy gapAtTwo 4 2 == [4] &&
      successor? gapAtTwo [1,1,3] == some [1,3,1] && (successor? gapAtTwo [4]).isNone do
    throw (IO.userError "nonmonotone successor example failed")
  let cases : List (String × (Nat → Nat)) :=
    [("all", fun _ => 1), ("ascending", id), ("distinct", (· + 1)), ("gapAtTwo", gapAtTwo)]
  for (name, σ) in cases do
    for n in [1:13] do
      for m in [1:n+1] do
        let rows := (Thesis.IRC.ircs σ n m).map fun p =>
          let greedy := match p.reverse with
            | z :: a :: front => some (front.reverse ++ Thesis.LexMin.greedy σ (a+z) (a+1))
            | _ => none
          Lean.Json.arr #[Lean.toJson p, Lean.toJson (successor? σ p), Lean.toJson greedy]
        IO.println (Lean.Json.arr #[Lean.toJson name, Lean.toJson n, Lean.toJson m,
          Lean.toJson rows]).compress
