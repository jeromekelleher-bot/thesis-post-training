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

def visitRows (log : List Event) : List (List Nat) :=
  log.filterMap fun e => match e with
    | .visit row => some row
    | _ => none

/-- A loop continuation inherits one entry from its caller. -/
theorem loop_counts (code : Step) (k : Nat) (a out : Array Nat) (log : List Event)
    (h : measureLoop code k a = some (out, log)) :
    log.count .enter = log.count .passed ∧
    log.count .enter + 1 = (visitRows log).length ∧
    log.count .failed = (visitRows log).length := by
  induction code generalizing k a out log with
  | visit n =>
    unfold measureLoop at h
    split at h
    · simp at h
      obtain ⟨rfl, rfl⟩ := h
      simp [visitRows]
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
      have hr : visitRows (Event.passed :: Event.enter :: (f ++ l)) = visitRows f ++ visitRows l := by
        simp [visitRows, List.filterMap_append]
      rw [hr]
      simp only [List.count_cons, List.count_append, List.length_append]
      simp
      omega
    · simp at h

/-- Erasing guard and entry events recovers the previous array interpreter,
including its final array and its behavior when the cursor is out of bounds. -/
theorem measureLoop_refines (code : Step) (k : Nat) (a : Array Nat) :
    (measureLoop code k a).map (fun (out, log) => (out, visitRows log)) = runArray code k a := by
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
          simp [visitRows, List.filterMap_append]
    · rfl

/-- Each entry and each failed test corresponds to one output. Across the
whole execution there is one successful guard for each non-root invocation. -/
theorem exact_counts (σ : Nat → Nat) (hpos : ∀ k, 0 < k → 0 < σ k)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ log, trace σ n m = some log ∧ visitRows log = ircs σ n m ∧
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
    have hrows : visitRows log = ircs σ n m := by simpa [hr] using hv
    obtain ⟨hp, he, hf⟩ := loop_counts _ _ _ _ _ hr
    have hc : (visitRows log).length = C σ n m := by
      rw [hrows, length_ircs, counter_eq_C σ hpos n m hm]
    refine ⟨.enter :: log, rfl, hrows, ?_⟩
    simp [hp, ← hc, ← he, hf]

/-- A unit entry charge is the thesis invocation count. For weighted work, each
guard's evaluation of σ belongs to its passed or failed test. The successful
iteration also pays for the write, child-call arguments (including σ), and
increment on return. The failed test includes the final write and return.
Generation starts with an available buffer. Initial allocation, construction
of the Step tree, trace storage and consumption of a visit carry no charge. -/
def work (entry pass fail : Nat) (log : List Event) : Nat :=
  entry * log.count .enter + pass * log.count .passed + fail * log.count .failed

/-- Theorem 4.3 in the author's cost convention: one charge per invocation,
including the root. There is exactly one charge per admissible composition. -/
theorem invocation_cost (σ : Nat → Nat) (hpos : ∀ k, 0 < k → 0 < σ k)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ log, trace σ n m = some log ∧ visitRows log = ircs σ n m ∧
      work 1 0 0 log = C σ n m := by
  obtain ⟨log, hr, hv, he, _⟩ := exact_counts σ hpos hmono hm hmn
  exact ⟨log, hr, hv, by simpa [work] using he⟩

/-- The root has no incoming successful iteration, leaving the weighted
total exactly one successful-iteration charge below the linear bound. -/
theorem work_exact (σ : Nat → Nat) (hpos : ∀ k, 0 < k → 0 < σ k)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (entry pass fail : Nat) :
    ∃ log, trace σ n m = some log ∧ visitRows log = ircs σ n m ∧
      work entry pass fail log + pass = (entry + pass + fail) * C σ n m := by
  obtain ⟨log, hr, hv, he, hp, hf⟩ := exact_counts σ hpos hmono hm hmn
  refine ⟨log, hr, hv, ?_⟩
  have h := congrArg (pass * ·) hp
  simp only [Nat.mul_add, Nat.mul_one] at h
  simp only [work, he, hf, Nat.add_mul]
  omega

/-- With fixed block charges, the total work is linear in the output count. -/
theorem constant_amortised (σ : Nat → Nat) (hpos : ∀ k, 0 < k → 0 < σ k)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (entry pass fail : Nat) :
    ∃ log, trace σ n m = some log ∧ visitRows log = ircs σ n m ∧
      work entry pass fail log ≤ (entry + pass + fail) * C σ n m := by
  obtain ⟨log, hr, hv, hw⟩ := work_exact σ hpos hmono hm hmn entry pass fail
  exact ⟨log, hr, hv, by omega⟩

end Thesis.RecGen
