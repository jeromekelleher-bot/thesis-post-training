module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

@[expose] public section

namespace Thesis

/-- The thesis extends the partition function by zero below zero. -/
def partitionCount : Int → Nat
  | .ofNat n => Fintype.card (Nat.Partition n)
  | .negSucc _ => 0

example : partitionCount (-1) = 0 := rfl
example : partitionCount 0 = 1 := by simp [partitionCount]

end Thesis
