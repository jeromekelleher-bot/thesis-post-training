module

public import Thesis.Algorithms.LexMin

@[expose] public section

namespace Thesis.RuleGen

/-- Only the first `live` cells are visited. Cells beyond them may hold earlier outputs. -/
structure Buffer where
  live : Nat
  cells : Array Nat
  deriving Repr, DecidableEq

def Buffer.parts (b : Buffer) : List Nat := b.cells.toList.take b.live

/-- The inner loop of RuleGen, from its guard through its final write.
The zero-based cursor points at the next cell to overwrite. Successful completion
returns the new live length. Exhausted fuel or an out-of-bounds write returns none. -/
def fill (σ : Nat → Nat) : Nat → Nat → Nat → Nat → Array Nat → Option Buffer
  | 0, _, _, _, _ => none
  | fuel + 1, x, y, k, cells =>
    if hk : k < cells.size then
      if σ x ≤ y then
        fill σ fuel (σ x) (y - σ x) (k + 1) (cells.set k x hk)
      else some ⟨k + 1, cells.set k (x + y) hk⟩
    else none

private theorem take_after_write (cells : Array Nat) (k x : Nat) (hk : k < cells.size) :
    ((cells.set k x hk).toList.take (k + 1)) = cells.toList.take k ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hk)]
  simp [List.take_set_of_le]

/-- With space and fuel for the remaining total, every write is in bounds. The live
prefix ends in exactly the greedy suffix, and every cell after it retains its value. -/
theorem fill_refines (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (fuel x y k : Nat) (cells : Array Nat) (hx : 0 < x) (hf : x + y ≤ fuel)
    (hspace : k + (x + y) ≤ cells.size) :
    ∃ b, fill σ fuel x y k cells = some b ∧
      k < b.live ∧ b.live ≤ b.cells.size ∧ b.cells.size = cells.size ∧
      b.parts = cells.toList.take k ++ LexMin.greedy σ (x + y) x ∧
      b.cells.toList.drop b.live = cells.toList.drop b.live := by
  induction fuel generalizing x y k cells with
  | zero => omega
  | succ fuel ih =>
    have hk : k < cells.size := by omega
    rw [LexMin.greedy]
    by_cases h : σ x ≤ y
    · have total : σ x + (y - σ x) = y := by omega
      obtain ⟨b, run, lt, le, size, parts, tail⟩ :=
        ih (σ x) (y - σ x) (k + 1) (cells.set k x hk) (hpos x hx)
          (by omega) (by simp only [Array.size_set]; omega)
      refine ⟨b, ?_, by omega, le, by simpa using size, ?_, ?_⟩
      · simpa [fill, hk, h] using run
      · rw [take_after_write] at parts
        simpa [hx, h, total, List.append_assoc] using parts
      · simpa [List.drop_set_of_lt (show k < b.live by omega)] using tail
    · rw [dite_eq_right (show ¬(0 < x ∧ x + σ x ≤ x + y) by omega)]
      refine ⟨⟨k + 1, cells.set k (x + y) hk⟩, ?_, Nat.lt_succ_self k, ?_, by simp, ?_, ?_⟩
      · simp [fill, hk, h]
      · simp only [Array.size_set]; omega
      · exact take_after_write cells k (x + y) hk
      · simp [List.drop_set_of_lt]

/-- RuleGen and the standalone LexMin loop expose identical live outputs when
started with the same prefix and locals. The initial unused cells are arbitrary. -/
theorem fill_eq_lexMin (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (fuel x y k : Nat) (cells : Array Nat) (hx : 0 < x) (hf : x + y ≤ fuel)
    (hspace : k + (x + y) ≤ cells.size) :
    (fill σ fuel x y k cells).map Buffer.parts =
      (LexMin.loop σ fuel x y (cells.toList.take k).toArray).map Array.toList := by
  obtain ⟨_, run, _, _, _, parts, _⟩ := fill_refines σ hpos fuel x y k cells hx hf hspace
  simp [run, LexMin.loop_refines σ hpos fuel x y _ hx hf, parts]

/-- One outer iteration, including the two array reads before the inner loop.
A singleton is already the final visit and has no successor step. -/
def advance (σ : Nat → Nat) (fuel : Nat) (b : Buffer) : Option Buffer :=
  if h : 2 ≤ b.live ∧ b.live ≤ b.cells.size then
    let y := b.cells[b.live - 1]'(by omega) - 1
    let k := b.live - 2
    let x := b.cells[k]'(by dsimp [k]; omega) + 1
    fill σ fuel x y k b.cells
  else none

/-- A step replaces the last two live parts a,z with the greedy suffix of total
a+z and lower bound a+1. This also covers the seed a=m-1, z=n-m+1. -/
theorem advance_refines (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (fuel a z : Nat) (front spare : List Nat) (hz : 0 < z) (hf : a + z ≤ fuel)
    (hspace : a + z ≤ 2 + spare.length) (cells : Array Nat)
    (layout : cells = (front ++ [a, z] ++ spare).toArray) :
    ∃ b, advance σ fuel ⟨front.length + 2, cells⟩ = some b ∧
      b.parts = front ++ LexMin.greedy σ (a + z) (a + 1) ∧
      b.cells.size = cells.size ∧ b.live ≤ b.cells.size ∧
      b.cells.toList.drop b.live = cells.toList.drop b.live := by
  subst cells
  let cells := (front ++ [a, z] ++ spare).toArray
  have size : cells.size = front.length + 2 + spare.length := by simp [cells]; omega
  have total : a + 1 + (z - 1) = a + z := by omega
  obtain ⟨b, run, _, le, cap, parts, tail⟩ :=
    fill_refines σ hpos fuel (a + 1) (z - 1) front.length cells (by omega)
      (by omega) (by omega)
  refine ⟨b, ?_, ?_, cap, le, tail⟩
  · have a_read : cells[front.length] = a := by simp [cells, List.append_assoc]
    have z_read : cells[front.length + 1] = z := by simp [cells, List.append_assoc]
    change advance σ fuel ⟨front.length + 2, cells⟩ = some b
    simpa [advance, size, a_read, z_read] using run
  · simpa [cells, total, List.append_assoc] using parts

end Thesis.RuleGen
