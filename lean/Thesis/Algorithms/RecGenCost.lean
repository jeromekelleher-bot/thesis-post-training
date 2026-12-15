module

public import Thesis.Algorithms.RecGen
public import Thesis.IRC.Counting

@[expose] public section

namespace Thesis.RecGen

open Thesis.IRC

inductive Event where
  | enter
  | passed
  | failed
  | visit (row : List Nat)
  deriving Repr, DecidableEq

/-- Resume the while loop in an existing invocation. Only a child starts a new
invocation. The failed guard precedes the final array write and visit. -/
def measureLoop : Step → Nat → Array Nat → Option (Array Nat × List Event)
  | .visit n, k, a => do
    if h : k < a.size then
      let out := a.set k n h
      return (out, [.failed, .visit (out.toList.take (k + 1))])
    else none
  | .branch m body next, k, a => do
    if h : k < a.size then
      let (returned, first) ← measureLoop body (k + 1) (a.set k m h)
      let (out, rest) ← measureLoop next k returned
      return (out, .passed :: .enter :: (first ++ rest))
    else none

/-- Enter the initial invocation at the first array cell. -/
def trace (σ : Nat → Nat) (n m : Nat) : Option (List Event) :=
  (measureLoop (program σ n m) 0 (Array.replicate n 0)).map (fun (_, log) => .enter :: log)

def rows (log : List Event) : List (List Nat) :=
  log.filterMap fun e => match e with
    | .visit row => some row
    | _ => none

/-- A loop continuation inherits one entry from its caller. -/
theorem loop_counts (code : Step) (k : Nat) (a out : Array Nat) (log : List Event)
    (h : measureLoop code k a = some (out, log)) :
    log.count .enter = log.count .passed ∧
    log.count .enter + 1 = (rows log).length ∧
    log.count .failed = (rows log).length := by
  induction code generalizing k a out log with
  | visit n =>
    unfold measureLoop at h
    split at h
    · simp at h
      obtain ⟨rfl, rfl⟩ := h
      simp [rows]
    · simp at h
  | branch m body next ihb ihn =>
    unfold measureLoop at h
    split at h
    · obtain ⟨⟨r, f⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨o, l⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 := ihb _ _ _ _ hb
      have h2 := ihn _ _ _ _ hn
      have hr : rows (Event.passed :: Event.enter :: (f ++ l)) = rows f ++ rows l := by
        simp [rows, List.filterMap_append]
      rw [hr]
      simp only [List.count_cons, List.count_append, List.length_append]
      simp
      omega
    · simp at h

/-- Erasing guard and entry events recovers the previous array interpreter,
including its final array and its behavior when the cursor is out of bounds. -/
theorem measureLoop_refines (code : Step) (k : Nat) (a : Array Nat) :
    (measureLoop code k a).map (fun (out, log) => (out, rows log)) = runArray code k a := by
  induction code generalizing k a with
  | visit n =>
    unfold measureLoop runArray
    split <;> rfl
  | branch m body next ihBody ihNext =>
    unfold measureLoop runArray
    split
    · rename_i hk
      rw [← ihBody]
      cases hb : measureLoop body (k + 1) (a.set k m hk) with
      | none => rfl
      | some p =>
        obtain ⟨returned, first⟩ := p
        simp only [Option.map_some, bind, Option.bind]
        rw [← ihNext]
        cases hn : measureLoop next k returned with
        | none => rfl
        | some p =>
          obtain ⟨out, rest⟩ := p
          simp [rows, List.filterMap_append]
    · rfl

/-- Each entry and each failed test corresponds to one output. Across the
whole execution there is one successful guard for each non-root invocation. -/
theorem exact_counts (σ : Nat → Nat) (hpos : ∀ k, 0 < k → 0 < σ k)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ log, trace σ n m = some log ∧ rows log = ircs σ n m ∧
      log.count .enter = C σ n m ∧ log.count .passed + 1 = C σ n m ∧
      log.count .failed = C σ n m := by
  have hv := visits_exact σ hpos hmono hm hmn
  unfold visits at hv
  rw [← measureLoop_refines] at hv
  unfold trace
  cases hr : measureLoop (program σ n m) 0 (Array.replicate n 0) with
  | none => simp [hr] at hv
  | some pair =>
    obtain ⟨out, log⟩ := pair
    have hrows : rows log = ircs σ n m := by simpa [hr] using hv
    obtain ⟨hp, he, hf⟩ := loop_counts _ _ _ _ _ hr
    have hc : (rows log).length = C σ n m := by
      rw [hrows, length_ircs, counter_eq_C σ hpos n m hm]
    refine ⟨.enter :: log, rfl, hrows, ?_⟩
    simp [hp, ← hc, ← he, hf]

/-- Fixed charges for the listing's three straight-line blocks. Entry includes
x ← m. A successful test includes its guard, write, child-call setup and the
increment on return. A failed test includes its guard, final write and return.
The consumer of a visited prefix is free. -/
def work (entry pass fail : Nat) (log : List Event) : Nat :=
  entry * log.count .enter + pass * log.count .passed + fail * log.count .failed

/-- Theorem 4.3. With fixed block costs, the total generation work is bounded
by a constant times the number of admissible compositions. -/
theorem constant_amortised (σ : Nat → Nat) (hpos : ∀ k, 0 < k → 0 < σ k)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (entry pass fail : Nat) :
    ∃ log, trace σ n m = some log ∧ rows log = ircs σ n m ∧
      work entry pass fail log ≤ (entry + pass + fail) * C σ n m := by
  obtain ⟨log, hr, hv, he, hp, hf⟩ := exact_counts σ hpos hmono hm hmn
  refine ⟨log, hr, hv, ?_⟩
  simp only [work, he, hf, Nat.add_mul]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left pass (by omega)) _) _

end Thesis.RecGen
