module

public import Std

@[expose] public section

namespace Thesis.RuleAsc

/-- The portion of the array strictly before the working slot is live. Unused slots
are never read. At the end of a block the last write and the visit are consecutive. -/
inductive PC where
  | fill (pre : List Nat) (x y : Nat)
  | next (active : List Nat)
  deriving Repr, DecidableEq

inductive Event where
  | write (index value : Nat)
  | visit (parts : List Nat)
  deriving Repr, DecidableEq

/-- A transition from next reads the last two live slots (or halts on a singleton).
Indices in write events are zero based, as in the archived tape. -/
inductive Step : PC → List Event → PC → Prop where
  | push (p : List Nat) (x y : Nat) (h : x ≤ y) :
      Step (.fill p x y) [.write p.length x] (.fill (p ++ [x]) x (y-x))
  | finish (p : List Nat) (x y : Nat) (h : y < x) :
      Step (.fill p x y) [.write p.length (x+y), .visit (p ++ [x+y])] (.next (p ++ [x+y]))
  | advance (p : List Nat) (u v : Nat) :
      Step (.next (p ++ [u,v])) [] (.fill p (u+1) (v-1))

inductive Steps : PC → List Event → PC → Prop where
  | refl (s) : Steps s [] s
  | cons {s t u e es} : Step s e t → Steps t es u → Steps s (e ++ es) u

theorem Steps.append {s t u e f} (a : Steps s e t) (b : Steps t f u) :
    Steps s (e ++ f) u := by
  induction a with
  | refl => simpa using b
  | cons h _ ih => simpa [List.append_assoc] using Steps.cons h (ih b)

/-- After the first subtree, the last two parts are x,y. The next outer iteration
reads these and starts the second subtree with x+1,y-1. -/
def events (p : List Nat) (x y : Nat) : List Event :=
  if _h : 0 < x ∧ x ≤ y then
    [.write p.length x] ++ events (p ++ [x]) x (y-x) ++ events p (x+1) (y-1)
  else [.write p.length (x+y), .visit (p ++ [x+y])]
termination_by y
decreasing_by all_goals omega

theorem block_steps (p : List Nat) (x y : Nat) (hx : 0 < x) :
    Steps (.fill p x y) (events p x y) (.next (p ++ [x+y])) := by
  rw [events]
  split
  next h =>
    have hxy : x + (y - x) = y := by omega
    have hsum : x + 1 + (y - 1) = x + y := by omega
    have first := block_steps (p ++ [x]) x (y-x) hx
    rw [hxy, List.append_assoc] at first
    have second := block_steps p (x+1) (y-1) (by omega)
    rw [hsum] at second
    simpa [List.append_assoc] using Steps.cons (.push p x y h.2)
      (first.append (Steps.cons (.advance p x y) second))
  next h =>
    exact Steps.cons (.finish p x y (by omega)) (.refl _)
termination_by y
decreasing_by all_goals omega

/-- Trace after the two initialization writes. The first outer step reads [0,n]. -/
def trace (n : Nat) := events [] 1 (n-1)

theorem halts (n : Nat) (hn : 0 < n) :
    Steps (.next [0,n]) (trace n) (.next [n]) ∧
      ¬ ∃ e t, Step (.next [n]) e t := by
  constructor
  · have h := block_steps [] 1 (n-1) (by decide)
    have : 1 + (n-1) = n := by omega
    simpa [trace, this] using Steps.cons (.advance [] 0 n) h
  · rintro ⟨e,t,h⟩
    generalize hstate : PC.next [n] = s at h
    cases h with
    | advance p u v =>
      have eq := PC.next.inj hstate
      have := congrArg List.length eq
      simp at this
    | push => cases hstate
    | finish => cases hstate

def visits (e : List Event) : List (List Nat) := e.filterMap fun
  | .visit w => some w
  | .write _ _ => none

def writes (e : List Event) : Nat := (e.filter fun
  | .visit _ => false
  | .write _ _ => true).length

/-- The number of inner writes is one less than the number of leaves of the
two-branch traversal. Each leaf contributes one further write before its visit. -/
theorem block_writes (p : List Nat) (x y : Nat) (hx : 0 < x) :
    writes (events p x y) + 1 = 2 * (visits (events p x y)).length := by
  rw [events]
  split
  next h =>
    have a := block_writes (p ++ [x]) x (y-x) hx
    have b := block_writes p (x+1) (y-1) (by omega)
    simp [writes, visits, List.filter_append, List.filterMap_append] at *
    omega
  next => simp [writes, visits]
termination_by y
decreasing_by all_goals omega

/-- Deterministic reading of the two live suffix slots. A singleton has no next step. -/
def step? : PC → Option (List Event × PC)
  | .fill p x y =>
    if x ≤ y then some ([.write p.length x], .fill (p ++ [x]) x (y-x))
    else some ([.write p.length (x+y), .visit (p ++ [x+y])], .next (p ++ [x+y]))
  | .next a => match a.reverse with
    | v :: u :: rev => some ([], .fill rev.reverse (u+1) (v-1))
    | _ => none

theorem step_exec {s e t} (h : Step s e t) : step? s = some (e,t) := by
  cases h with
  | push _ _ _ h => simp [step?, h]
  | finish _ _ _ h => simp [step?, Nat.not_le_of_lt h]
  | advance => simp [step?]

/-- Exhaustion at a live state returns none. Return the emitted events only on halt. -/
def run : Nat → PC → Option (List Event × PC)
  | 0, s => if (step? s).isNone then some ([],s) else none
  | fuel+1, s =>
    match step? s with
    | none => some ([],s)
    | some (e,t) => (run fuel t).map fun (rest, halted) => (e ++ rest, halted)

/-- A visit pays for the following outer-loop advance, whose event list is empty. -/
private def credit : PC → Nat
  | .fill .. => 0
  | .next .. => 1

private theorem step_length {s t e} (h : Step s e t) :
    1 + credit t = e.length + credit s := by cases h <;> rfl

private theorem runs_of_steps {s t es} (h : Steps s es t) (done : step? t = none) :
    ∃ steps, steps + credit t = es.length + credit s ∧
      ∀ fuel ≥ steps, run fuel s = some (es,t) := by
  induction h with
  | refl s =>
    exact ⟨0, rfl, fun fuel _ => by cases fuel <;> simp [run, done]⟩
  | cons h _ ih =>
    obtain ⟨b, count, hb⟩ := ih done
    refine ⟨b+1, ?_, ?_⟩
    · rw [List.length_append]
      have := step_length h
      omega
    · intro fuel hf
      cases fuel with
      | zero => omega
      | succ f => simp [run, step_exec h, hb f (by omega)]

theorem run_halts (n fuel : Nat) (hn : 0 < n) (hf : (trace n).length ≤ fuel) :
    run fuel (.next [0,n]) = some (trace n, .next [n]) := by
  obtain ⟨steps, hc, hrun⟩ := runs_of_steps (halts n hn).1 (by rfl)
  simp [credit] at hc
  exact hrun fuel (hc ▸ hf)

theorem event_length (es : List Event) : es.length = writes es + (visits es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [writes, visits] at * <;> omega

theorem write_in_bounds (p : List Nat) (x y i v : Nat) (hx : 0 < x)
    (hmem : Event.write i v ∈ events p x y) : i < p.length + x + y := by
  rw [events] at hmem
  split at hmem
  next h =>
    simp only [List.mem_append, List.mem_singleton, Event.write.injEq] at hmem
    rcases hmem with ((⟨rfl, _⟩ | hmem) | hmem)
    · omega
    · have := write_in_bounds (p ++ [x]) x (y-x) i v hx hmem
      simp at this
      omega
    · have := write_in_bounds p (x+1) (y-1) i v (by omega) hmem
      omega
  next => simp only [List.mem_cons, Event.write.injEq, List.not_mem_nil, or_false,
            reduceCtorEq] at hmem; omega
termination_by y
decreasing_by all_goals omega

/-- Mathematical specification on lists, independent of the control states. -/
def OrderedFrom (m : Nat) : List Nat → Prop
  | [] => True
  | a :: rest => m ≤ a ∧ OrderedFrom a rest

def Valid (n m : Nat) (l : List Nat) := l ≠ [] ∧ l.sum = n ∧ OrderedFrom m l

/-- Ordered partition buckets: the first starts with m; the second starts above m. -/
def parts (m y : Nat) : List (List Nat) :=
  if _h : 0 < m ∧ m ≤ y then
    (parts m (y-m)).map (m :: ·) ++ parts (m+1) (y-1)
  else [[m+y]]
termination_by y
decreasing_by all_goals omega

theorem block_visits (p : List Nat) (x y : Nat) :
    visits (events p x y) = (parts x y).map (p ++ ·) := by
  rw [events, parts]
  split
  next h =>
    simp only [List.map_append, List.map_map]
    have a := block_visits (p ++ [x]) x (y-x)
    have b := block_visits p (x+1) (y-1)
    simpa [visits, List.filterMap_append, Function.comp_def, List.append_assoc] using
      (congr (congrArg List.append a) b)
  next _ => simp [visits]
termination_by y
decreasing_by all_goals omega

private theorem valid_split (x y : Nat) (hx : 0 < x) (hxy : x ≤ y) (l : List Nat) :
    Valid (x+y) x l ↔
      (∃ t, Valid y x t ∧ x :: t = l) ∨ Valid (x+y) (x+1) l := by
  cases l with
  | nil => simp [Valid]
  | cons a t =>
    simp only [Valid, List.cons_ne_nil, ne_eq, not_false_eq_true, true_and,
      List.sum_cons, OrderedFrom, List.cons.injEq]
    constructor
    · rintro ⟨hs, ha, ht⟩
      by_cases h : x = a
      · subst a
        left
        refine ⟨t, ⟨?_, by omega, ht⟩, rfl, rfl⟩
        rintro rfl
        simp at hs
        omega
      · right
        exact ⟨hs, by omega, ht⟩
    · rintro (⟨u, ⟨_, hs, hu⟩, rfl, rfl⟩ | ⟨hs, ha, ht⟩)
      · exact ⟨by omega, Nat.le_refl _, hu⟩
      · exact ⟨hs, by omega, ht⟩

private theorem valid_single (x y : Nat) (h : y < x) (l : List Nat) :
    Valid (x+y) x l ↔ l = [x+y] := by
  constructor
  · rintro ⟨hne, hs, ho⟩
    cases l with
    | nil => contradiction
    | cons a t =>
      cases t with
      | nil => simpa using hs
      | cons b bs =>
        have hxa := ho.1
        have hab := ho.2.1
        simp only [List.sum_cons] at hs
        omega
  · rintro rfl
    simp [Valid, OrderedFrom]

theorem mem_parts (x y : Nat) (hx : 0 < x) (l : List Nat) :
    l ∈ parts x y ↔ Valid (x+y) x l := by
  rw [parts]
  split
  next h =>
    have hfirst : x + (y-x) = y := by omega
    have hsecond : x+1+(y-1) = x+y := by omega
    simp only [List.mem_append, List.mem_map, mem_parts x (y-x) hx, hfirst,
      mem_parts (x+1) (y-1) (by omega), hsecond, valid_split x y hx h.2 l]
  next h =>
    simp [valid_single x y (by omega) l]
termination_by y
decreasing_by all_goals omega

theorem parts_sorted (x y : Nat) (hx : 0 < x) :
    (parts x y).Pairwise (· < ·) := by
  rw [parts]
  split
  next h =>
    rw [List.pairwise_append]
    refine ⟨?_, parts_sorted (x+1) (y-1) (by omega), ?_⟩
    · rw [List.pairwise_map]
      exact (parts_sorted x (y-x) hx).imp fun Hab => List.Lex.cons Hab
    · intro a ha b hb
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      have hv := (mem_parts (x+1) (y-1) (by omega) b).mp hb
      cases b with
      | nil => exact (hv.1 rfl).elim
      | cons k rest => exact List.Lex.rel (by have := hv.2.2.1; omega)
  next => simp
termination_by y
decreasing_by all_goals omega

theorem visits_parts (n : Nat) :
    visits (trace n) = parts 1 (n-1) := by simp [trace, block_visits]

theorem visits_iff (n : Nat) (hn : 0 < n) (l : List Nat) :
    l ∈ visits (trace n) ↔ Valid n 1 l := by
  rw [visits_parts, mem_parts 1 _ (by decide)]
  have : 1 + (n-1) = n := by omega
  rw [this]

theorem visits_sorted (n : Nat) : (visits (trace n)).Pairwise (· < ·) := by
  rw [visits_parts]
  exact parts_sorted 1 _ (by decide)

end Thesis.RuleAsc
