import Lean.Data.Json
import Thesis.Algorithms.RuleAscLog
import Thesis.IRC.Alladi

open Thesis.RuleAsc

/-- Emit the loop-body interpreter's visits and zero-based tape marks for
independent comparison. Failure to halt within the supplied test budget is an error. -/
private def mark (e : Instruction) : List Nat :=
  match e with
  | .initZero => [2, 0, 0]
  | .initTotal n => [3, 1, n]
  | .readLast i v | .readPrevious i v | .writeInner i v | .writeFinal i v => [e.line, i, v]
  | _ => [e.line]

def main : IO Unit := do
  for n in [1:26] do
    let some (es, .next [last]) := run 20000 (.next [0, n])
      | throw (IO.userError s!"exhausted fuel or unexpected final state for n={n}")
    unless last == n && es == trace n do
      throw (IO.userError s!"trace mismatch for n={n}")
    let mut marks : Array (Nat × Nat) := #[(0,0), (1,0)]
    let mut count := 0
    for e in es do
      match e with
      | .write i _ => marks := marks.push (i, count)
      | .visit _ => count := count + 1
    let some (log, _) := rawLog n 20000 | throw (IO.userError "logged interpreter exhausted fuel")
    -- Mathlib's Composition enumeration has 2^(n-1) elements.
    let alladi := if n ≤ 10 then some (Thesis.Alladi.withoutTwo n).card else none
    IO.println (Lean.Json.mkObj [
      ("n", Lean.toJson n), ("visits", Lean.toJson (visits es)),
      ("writes", Lean.toJson marks), ("instructions", Lean.toJson (log.map mark)), ("without_two", Lean.toJson alladi)]).compress
