module

public import Thesis.Algorithms.RuleAsc
public import Thesis.Partitions
public import Mathlib.Data.Multiset.Sort

@[expose] public section

namespace Thesis.RuleAsc

theorem ordered_iff (m : Nat) (l : List Nat) :
    OrderedFrom m l ↔ l.Pairwise (· ≤ ·) ∧ ∀ x ∈ l, m ≤ x := by
  induction l generalizing m with
  | nil => simp [OrderedFrom]
  | cons a t ih =>
    simp only [OrderedFrom, ih, List.pairwise_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨hma, ht, hat⟩
      exact ⟨⟨hat, ht⟩, hma, fun x hx => hma.trans (hat x hx)⟩
    · rintro ⟨⟨hat, ht⟩, hma, _⟩
      exact ⟨hma, ht, hat⟩

def visitEquiv (n : Nat) (hn : 0 < n) :
    ↥(visits (trace n)).toFinset ≃ Nat.Partition n where
  toFun l :=
    let h := (visits_iff n hn l.val).mp (List.mem_toFinset.mp l.property)
    ⟨l.val, fun hx => ((ordered_iff 1 l.val).mp h.2.2).2 _ hx, by simpa using h.2.1⟩
  invFun q := by
    let l := q.parts.sort (· ≤ ·)
    have hcoe : (l : Multiset Nat) = q.parts := Multiset.sort_eq ..
    have hsum : l.sum = n := by rw [← Multiset.sum_coe, hcoe, q.parts_sum]
    refine ⟨l, List.mem_toFinset.mpr ((visits_iff n hn l).mpr ⟨?_, hsum, ?_⟩)⟩
    · intro h; simp [h] at hsum; omega
    · exact (ordered_iff 1 l).mpr ⟨Multiset.pairwise_sort .., fun _ h =>
        q.parts_pos ((Multiset.mem_sort ..).mp h)⟩
  left_inv l := by
    apply Subtype.ext
    change (l.val : Multiset Nat).sort (· ≤ ·) = l.val
    rw [Multiset.coe_sort]
    apply List.mergeSort_eq_self
    exact ((ordered_iff 1 _).mp ((visits_iff n hn _).mp (List.mem_toFinset.mp l.property)).2.2).1
  right_inv q := Nat.Partition.ext (Multiset.sort_eq ..)

theorem visit_count (n : Nat) (hn : 0 < n) :
    (visits (trace n)).length = partitionCount n := by
  change _ = Fintype.card (Nat.Partition n)
  have hnodup : (visits (trace n)).Nodup := (visits_sorted n).imp fun h => ne_of_lt h
  rw [← List.toFinset_card_of_nodup hnodup, ← Fintype.card_coe]
  exact Fintype.card_congr (visitEquiv n hn)

theorem charged_writes (n : Nat) (hn : 0 < n) :
    writes (trace n) = 2 * partitionCount n - 1 := by
  have h := block_writes [] 1 (n-1) (by decide)
  change writes (trace n) + 1 = 2 * (visits (trace n)).length at h
  rw [visit_count n hn] at h
  omega

/-- This much fuel suffices for the literal outer/inner machine, including the
initial advance. Initialization writes belong to the raw tape only. -/
theorem run_partition_bound (n : Nat) (hn : 0 < n) :
    run (3 * partitionCount n - 1) (.next [0,n]) =
      some (trace n, .next [n]) := by
  apply run_halts n _ hn
  rw [event_length, charged_writes n hn, visit_count n hn]
  omega

end Thesis.RuleAsc
