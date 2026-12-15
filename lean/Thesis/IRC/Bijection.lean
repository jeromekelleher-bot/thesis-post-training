module

public import Thesis.IRC.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Set.Image

@[expose] public section

namespace Thesis.IRC

/-- An IRC of `n` whose first part is at least `m`. -/
def Bounded (σ : Nat → Nat) (n m : Nat) (l : List Nat) : Prop :=
  IsIRC σ n l ∧ m ≤ l.headD 0

/-- The singleton base case. -/
theorem bounded_singleton (σ : Nat → Nat) {n : Nat} (hn : 0 < n) :
    Bounded σ n n [n] :=
  ⟨⟨by simp, by simp, by simpa using hn, trivial⟩, Nat.le_refl n⟩

theorem cons_iff (σ : Nat → Nat) {n x : Nat} (hx : 0 < x) (hxn : x < n)
    (t : List Nat) :
    Bounded σ n x (x :: t) ↔ Bounded σ (n - x) (σ x) t := by
  cases t with
  | nil =>
    constructor
    · rintro ⟨⟨_, hsum, _, _⟩, _⟩
      simp at hsum
      omega
    · rintro ⟨⟨hne, _⟩, _⟩
      exact absurd rfl hne
  | cons y ys =>
    constructor
    · rintro ⟨⟨_, hsum, hpos, hadj⟩, _⟩
      refine ⟨⟨by simp, ?_, ?_, hadj.2⟩, hadj.1⟩
      · rw [List.sum_cons] at hsum
        omega
      · intro z hz
        exact hpos z (List.mem_cons_of_mem x hz)
    · rintro ⟨⟨_, hsum, hpos, hadj⟩, hhead⟩
      refine ⟨⟨by simp, ?_, ?_, ?_⟩, Nat.le_refl x⟩
      · rw [List.sum_cons, hsum]
        omega
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hx
        · exact hpos z hz
      · show σ x ≤ y ∧ Adjacent σ (y :: ys)
        exact ⟨hhead, hadj⟩

/-- A list with head `x` is recovered by prefixing `x` to its tail. -/
theorem cons_tail_of_head?_eq {l : List Nat} {x : Nat} (h : l.head? = some x) :
    x :: l.tail = l := by
  cases l with
  | nil => simp at h
  | cons a t =>
    simp at h
    simp [h]

/-- Prefixing `x` identifies admissible tails with IRCs of `n` headed by `x`. -/
def fundamental_bijection (σ : Nat → Nat) (hσ : ∀ a, 0 < a → 0 < σ a)
    {n x : Nat} (hx : 0 < x) (hle : x + σ x ≤ n) :
    Equiv {t : List Nat // Bounded σ (n - x) (σ x) t}
      {l : List Nat // IsIRC σ n l ∧ l.head? = some x} :=
  have hxn : x < n := by
    have := hσ x hx
    omega
  { toFun := fun t =>
      ⟨x :: t.val, ((cons_iff σ hx hxn t.val).mpr t.property).1, rfl⟩
    invFun := fun l =>
      ⟨l.val.tail, (cons_iff σ hx hxn l.val.tail).mp
        ⟨by
          rw [cons_tail_of_head?_eq l.property.2]
          exact l.property.1,
         Nat.le_refl x⟩⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun l => Subtype.ext (cons_tail_of_head?_eq l.property.2) }

/-- The set equality printed in the thesis, using the two maps of the bijection. -/
theorem fundamental_image (σ : Nat → Nat) (hσ : ∀ a, 0 < a → 0 < σ a)
    {n x : Nat} (hx : 0 < x) (hle : x + σ x ≤ n) :
    List.cons x '' {t | Bounded σ (n - x) (σ x) t} =
      {l | IsIRC σ n l ∧ l.head? = some x} := by
  let e := fundamental_bijection σ hσ hx hle
  ext l
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (e ⟨t, ht⟩).property
  · intro hl
    let t := e.symm ⟨l, hl⟩
    exact ⟨t.val, t.property, congrArg Subtype.val (e.apply_symm_apply ⟨l, hl⟩)⟩

end Thesis.IRC
