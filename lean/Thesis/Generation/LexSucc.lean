module

public import Thesis.Algorithms.RuleGen

@[expose] public section

namespace Thesis.LexSucc

open Thesis.IRC

/-- Corrected Definition 4.1 (erratum 4). The first differing part may be the last
shared position. At equal total, positive parts rule out a proper prefix. -/
theorem lt_iff_first_difference {σ : Nat → Nat} {n : Nat} {p q : List Nat}
    (hp : IsIRC σ n p) (hq : IsIRC σ n q) :
    p < q ↔ ∃ (i : Nat) (hi : i < p.length) (hi' : i < q.length),
      (∀ j, (hj : j < i) → p[j]'(Nat.lt_trans hj hi) = q[j]'(Nat.lt_trans hj hi')) ∧
      p[i] < q[i] := by
  rw [List.lt_iff_exists]
  refine or_iff_right ?_
  rintro ⟨eq, shorter⟩
  have nonempty : q.drop p.length ≠ [] := fun h => (Nat.not_le_of_lt shorter) (List.drop_eq_nil_iff.mp h)
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ nonempty
  have positive := List.sum_pos_iff_exists_pos_nat.mpr ⟨x, hx, hq.2.2.1 x (List.mem_of_mem_drop hx)⟩
  have total := congrArg List.sum (List.take_append_drop p.length q)
  rw [List.sum_append_nat, ← eq, hp.2.1, hq.2.1] at total
  omega

/-- Both compositions belong to the bounded set, and the successor is its least
member strictly above the input in lexicographic order. -/
def IsSuccessor (σ : Nat → Nat) (n m : Nat) (p q : List Nat) : Prop :=
  Bounded σ n m p ∧ Bounded σ n m q ∧ List.Lex (· < ·) p q ∧
    ∀ r, Bounded σ n m r → List.Lex (· < ·) p r → q = r ∨ List.Lex (· < ·) q r

/-- Two immediate successors of the same input agree by leastness. -/
theorem isSuccessor_unique {σ : Nat → Nat} {n m : Nat} {p q r : List Nat}
    (hq : IsSuccessor σ n m p q) (hr : IsSuccessor σ n m p r) : q = r := by
  rcases hq.2.2.2 r hr.2.1 hr.2.2.1 with eq | lt
  · exact eq
  rcases hr.2.2.2 q hq.2.1 hq.2.2.1 with eq | gt
  · exact eq.symm
  exact absurd (List.lt_trans (α := Nat) lt gt) (List.lt_irrefl q)

/-- The singleton [n] has no strictly larger admissible composition of total n. -/
theorem singleton_last (σ : Nat → Nat) {n m : Nat} {r : List Nat} (hr : Bounded σ n m r) :
    ¬ [n] < r := by
  cases r with
  | nil => exact (hr.1.1 rfl).elim
  | cons x xs =>
    by_cases h : n ≤ x
    · have hn := hr.1.2.2.1 x (by simp)
      have hs := hr.1.2.1
      simp only [List.sum_cons] at hs
      have eq := (bounded_self_iff σ (show 0 < n by omega) _).mp ⟨hr.1, h⟩
      rw [eq]
      exact List.lt_irrefl _
    · intro lt
      rcases List.cons_lt_cons_iff.mp lt with lt | ⟨eq, _⟩ <;> omega

/-- Removing the first part of a composition with a nonempty tail gives the
restricted tail set used by the prefix induction. -/
private theorem split_head {σ : Nat → Nat} {n m x : Nat} {xs : List Nat}
    (h : Bounded σ n m (x :: xs)) (hne : xs ≠ []) :
    0 < x ∧ x < n ∧ m ≤ x ∧ Bounded σ (n-x) (σ x) xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons y ys =>
    have hx := h.1.2.2.1 x (by simp)
    have hy := h.1.2.2.1 y (by simp)
    have hs := h.1.2.1
    simp only [List.sum_cons] at hs
    exact ⟨hx, by omega, h.2, (cons_iff σ hx (by omega) _).mp ⟨h.1, Nat.le_refl x⟩⟩

/-- An admissible suffix starting above a can replace the last pair, even with
a first-part bound on the whole composition and an arbitrary restriction. -/
theorem replace_pair {σ : Nat → Nat} {n m a z : Nat} (front : List Nat)
    {s : List Nat} (hp : Bounded σ n m (front ++ [a,z]))
    (hs : Bounded σ (a+z) (a+1) s) :
    Bounded σ n m (front ++ s) ∧ front ++ [a,z] < front ++ s := by
  induction front generalizing n m with
  | nil =>
    cases s with
    | nil => exact (hs.1.1 rfl).elim
    | cons b bs =>
      have hab : a+1 ≤ b := hs.2
      have hma : m ≤ a := hp.2
      have total : a+z = n := by simpa using hp.1.2.1
      exact ⟨⟨total ▸ hs.1, show m ≤ b by omega⟩, List.Lex.rel (by omega : a < b)⟩
  | cons x xs ih =>
    obtain ⟨hx, hxn, hm, ht⟩ := split_head hp (by simp)
    obtain ⟨valid, lt⟩ := ih ht
    exact ⟨⟨((cons_iff σ hx hxn _).mpr valid).1, hm⟩, List.Lex.cons lt⟩

/-- The witness in the penultimate-part lemma merges a and z (erratum 5).
It keeps the front and strictly increases the part immediately after it. -/
theorem penultimate_increase (σ : Nat → Nat) {n m a z : Nat} (front : List Nat)
    (hp : Bounded σ n m (front ++ [a,z])) :
    a < a+z ∧ Bounded σ n m (front ++ [a+z]) := by
  have hz := hp.1.2.2.1 z (by simp)
  have single := bounded_singleton σ (show 0 < a+z by omega)
  exact ⟨by omega, (replace_pair front hp ⟨single.1, show a+1 ≤ a+z by omega⟩).1⟩

/-- For any admissible list above the input, the proposed successor either
precedes it at an earlier part or shares the front and wins by suffix minimality. -/
theorem least_above {σ : Nat → Nat} {n m a z : Nat} (front : List Nat)
    {s : List Nat} (hs : LexMin.IsMinimum σ (a+z) (a+1) s)
    (hp : Bounded σ n m (front ++ [a,z])) {r : List Nat}
    (hr : Bounded σ n m r) (lt : front ++ [a,z] < r) :
    front ++ s = r ∨ front ++ s < r := by
  induction front generalizing n m r with
  | nil =>
    cases r with
    | nil => exact (hr.1.1 rfl).elim
    | cons b bs =>
      have total : a+z = n := by simpa using hp.1.2.1
      have hab : a < b := by
        rcases List.cons_lt_cons_iff.mp lt with gt | ⟨rfl, tailLt⟩
        · exact gt
        · have ha := hp.1.2.2.1 a (by simp)
          have hz := hp.1.2.2.1 z (by simp)
          have ht := (cons_iff σ ha (show a < n by omega) bs).mp ⟨hr.1, Nat.le_refl a⟩
          rw [show n-a = z by omega] at ht
          exact (singleton_last σ ht tailLt).elim
      exact hs.2 _ ⟨total.symm ▸ hr.1, hab⟩
  | cons x xs ih =>
    cases r with
    | nil => exact (hr.1.1 rfl).elim
    | cons b bs =>
      rcases List.cons_lt_cons_iff.mp lt with gt | ⟨rfl, tailLt⟩
      · exact Or.inr (List.Lex.rel gt)
      · obtain ⟨hx, hxn, _, ht⟩ := split_head hp (by simp)
        have tail := (cons_iff σ hx hxn bs).mp ⟨hr.1, Nat.le_refl x⟩
        rcases ih ht tail tailLt with eq | less
        · exact Or.inl (congrArg (x :: ·) eq)
        · exact Or.inr (List.Lex.cons less)

/-- Thesis succession rule, using the mathematical suffix minimum. -/
theorem successor_of_minimum (σ : Nat → Nat) {n m a z : Nat} (front : List Nat)
    {s : List Nat} (hp : Bounded σ n m (front ++ [a,z]))
    (hs : LexMin.IsMinimum σ (a+z) (a+1) s) :
    IsSuccessor σ n m (front ++ [a,z]) (front ++ s) := by
  obtain ⟨hq, lt⟩ := replace_pair front hp hs.1
  exact ⟨hp, hq, lt, fun _ hr above => least_above front hs hp hr above⟩

/-- The reference minimum gives an immediate successor for every positive restriction. -/
theorem successor_exists (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    {n m a z : Nat} (front : List Nat) (hp : Bounded σ n m (front ++ [a,z])) :
    ∃ s, LexMin.minimum? σ (a+z) (a+1) = some s ∧
      IsSuccessor σ n m (front ++ [a,z]) (front ++ s) := by
  have hz := hp.1.2.2.1 z (by simp)
  obtain ⟨s, eq, hs⟩ := LexMin.minimum_exists σ hpos (a+z) (a+1) (by omega) (by omega)
  exact ⟨s, eq, successor_of_minimum σ front hp hs⟩

/-- Under monotonicity the greedy suffix used in the RuleGen listing suffices. -/
theorem greedy_successor (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m a z : Nat} (front : List Nat) (hp : Bounded σ n m (front ++ [a,z])) :
    IsSuccessor σ n m (front ++ [a,z]) (front ++ LexMin.greedy σ (a+z) (a+1)) := by
  have hz := hp.1.2.2.1 z (by simp)
  exact successor_of_minimum σ front hp (LexMin.greedy_minimum σ hpos hmono _ _ (by omega) (by omega))

/-- Compute the abstract successor using the reference minimum of the suffix.
The final singleton has no successor. -/
def successor? (σ : Nat → Nat) (p : List Nat) : Option (List Nat) :=
  match p.reverse with
  | z :: a :: revFront => (LexMin.minimum? σ (a+z) (a+1)).map (revFront.reverse ++ ·)
  | _ => none

/-- Every admissible input other than [n] has a successor, and the computed
output is the least admissible composition strictly greater than the input.
The thesis takes σ from positive integers to positive integers. With Lean's
`Nat → Nat`, `hpos` expresses that codomain condition on the inputs used. -/
theorem successor_correct (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    {n m : Nat} {p : List Nat} (hp : Bounded σ n m p) (hne : p ≠ [n]) :
    ∃ q, successor? σ p = some q ∧ IsSuccessor σ n m p q := by
  cases e : p.reverse with
  | nil => exact (hp.1.1 (by simpa using congrArg List.reverse e)).elim
  | cons z revTail =>
    cases revTail with
    | nil =>
      have ep : p = [z] := by simpa using congrArg List.reverse e
      obtain rfl := ep
      have ez : z = n := by simpa using hp.1.2.1
      exact (hne (by rw [ez])).elim
    | cons a revFront =>
      have ep : p = revFront.reverse ++ [a,z] := by
        simpa [List.append_assoc] using congrArg List.reverse e
      obtain ⟨s, eq, succ⟩ := successor_exists σ hpos revFront.reverse (ep ▸ hp)
      exact ⟨_, by simp [successor?, e, eq], ep ▸ succ⟩

/-- A successful iteration from an admissible composition realizes the immediate
successor on the live prefix, with the same space and fuel bounds as RuleGen. -/
theorem advance_successor (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m a z : Nat} (front spare : List Nat) (hp : Bounded σ n m (front ++ [a,z]))
    (fuel : Nat) (hf : a+z ≤ fuel) (cells : Array Nat)
    (hspace : front.length + (LexMin.greedy σ (a+z) (a+1)).length ≤ cells.size)
    (layout : cells = (front ++ [a,z] ++ spare).toArray) :
    ∃ b, RuleGen.advance σ fuel ⟨front.length+2, cells⟩ = some b ∧
      IsSuccessor σ n m (front ++ [a,z]) b.parts := by
  have hz := hp.1.2.2.1 z (by simp)
  obtain ⟨b, s, run, parts, hs⟩ :=
    RuleGen.advance_minimum σ hpos hmono fuel a z front spare hz hf cells hspace layout
  exact ⟨b, run, parts ▸ successor_of_minimum σ front hp hs⟩

end Thesis.LexSucc
