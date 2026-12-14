import Lean.Data.Json
import Thesis.Algorithms.RuleAsc
import Thesis.IRC.Alladi

open Thesis.RuleAsc

/-- Emit the actual small-step interpreter's visits and zero-based tape marks for
independent comparison. Failure to halt within the supplied test budget is an error. -/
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
    -- Mathlib's Composition enumeration has 2^(n-1) elements.
    let alladi := if n ≤ 10 then some (Thesis.Alladi.withoutTwo n).card else none
    IO.println (Lean.Json.mkObj [
      ("n", Lean.toJson n), ("visits", Lean.toJson (visits es)),
      ("writes", Lean.toJson marks), ("without_two", Lean.toJson alladi)]).compress
