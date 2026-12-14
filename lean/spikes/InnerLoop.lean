module

public import Std.Tactic.Do

@[expose] public section

namespace Thesis.RuleAscSpike

open Std Do

structure Inner where
  remaining : Nat
  index : Nat
  writes : Nat

/-- A successful inner test writes x, removes x from y and advances k.
The spike checks balance after any supplied number of iterations. -/
def innerStep (x : Nat) (s : Inner) : Inner :=
  if x ≤ s.remaining then ⟨s.remaining - x, s.index + 1, s.writes + 1⟩ else s

def sweep (x : Nat) (s : Inner) (fuel : Nat) : Inner := Id.run do
  let mut state := s
  for _ in [:fuel] do
    state := innerStep x state
  return state

private theorem step_balance (x k : Nat) (s : Inner) (h : s.index = k + s.writes) :
    (innerStep x s).index = k + (innerStep x s).writes := by
  unfold innerStep
  split <;> simp_all [Nat.add_assoc]

def sweepDirect (x : Nat) (s : Inner) : Nat → Inner
  | 0 => s
  | f+1 => sweepDirect x (innerStep x s) f

theorem direct_balance (x k : Nat) (s : Inner) (fuel : Nat) (h : s.index = k + s.writes) :
    (sweepDirect x s fuel).index = k + (sweepDirect x s fuel).writes := by
  induction fuel generalizing s with
  | zero => exact h
  | succ _ ih => exact ih _ (step_balance x k s h)

-- The v4.36 toolchain retains the Std.Do mvcgen interface used in the design comparison.
set_option linter.deprecated.syntax false in
theorem sweep_balance (x y k fuel : Nat) :
    (sweep x ⟨y, k, 0⟩ fuel).index = k + (sweep x ⟨y, k, 0⟩ fuel).writes := by
  generalize heq : sweep x ⟨y, k, 0⟩ fuel = final
  apply Id.of_wp_run_eq heq
  mvcgen [sweep]
  case inv1 => exact ⇓⟨_, s⟩ => ⌜s.index = k + s.writes⌝
  all_goals mleave
  all_goals first | apply step_balance <;> assumption | simp_all

end Thesis.RuleAscSpike
