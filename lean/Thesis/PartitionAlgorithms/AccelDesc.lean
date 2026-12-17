module

public import Thesis.PartitionAlgorithms.Enumeration
public import Thesis.PartitionAlgorithms.LogCosts

@[expose] public section

/-!
# AccelDesc, the algorithm of Zoghbi and Stojmenović (Chapter 5)

Source: `thesis/gap/gap.tex`. All counts are read off the log of an actual run.

| Source | Lines | Declarations |
|---|---|---|
| `alg-accel-desc` | 2583–2622 | `fillOnes`, `spread`, `finish`, `step`, `mainLoop`, `listing`, `run` |
| visits in reverse lexicographic order | 2624–2636 | `correct` |
| `lem-freq-alg-accel-desc-q=q-1` | 2666–2675 | `freq_decrement` |
| `lem-freq-alg-accel-desc-q=q+1-e+…` | 2677–2690 | `freq_increments` |
| `the-trs-alg-accel-desc` | 2699–2710 | `total_reads` |
| `the-tws-alg-accel-desc` | 2712–2727 | `total_writes` |
| the stated domain n ≥ 1 | 2588 | `run_one` |

Listing line numbers: 1 `k ← 1`, 2 `q ← 1`, 3 `d_2 … d_n ← 1 … 1`, 4 `d_1 ← n`, 5 visit `d_1`,
6 while `q ≠ 0`, 7 if `d_q = 2`, 8 `k ← k + 1`, 9 `d_q ← 1`, 10 `q ← q - 1`, 11 else,
12 `m ← d_q - 1`, 13 `n' ← k - q + 1`, 14 `d_q ← m`, 15 while `n' ≥ m`, 16 `q ← q + 1`,
17 `d_q ← m`, 18 `n' ← n' - m`, 19 end while, 20 if `n' = 0`, 21 `k ← q`, 22 else,
23 `k ← q + 1`, 24 if `n' > 1`, 25 `q ← q + 1`, 26 `d_q ← n'`, 27 end if, 28 end if, 29 end if,
30 visit `d_1 … d_k`, 31 end while.

Logging conventions.

* The test on line 7 reads `d_q`. It is logged as one read, whose value determines the outcome,
  so the frequency of line 7 is the number of times the line is executed.
* Line 3 is logged as n - 1 writes, one for each cell.

Errata.

* Line 2588 requires n ≥ 1, but the listing has no halting run for n = 1. There d_1 = 1 is not
  2, so m = 0 on line 12 and the loop on lines 15–19 never ends: q grows past every array
  (`run_one`). The theorems below need n ≥ 2. The decrement and increment lemmas could not hold
  at n = 1 in any case, since they would give 0 and -1.
-/

namespace Thesis.AccelDesc

open Thesis.Listing Thesis.PartitionAlgorithms

/-- The assignment on line 3: write 1 to the j cells from index i on. -/
def fillOnes (i : Nat) : Nat → Machine Unit
  | 0 => return ()
  | j + 1 => do
    writeCell 3 i 1
    fillOnes (i + 1) j

/-- The loop on lines 15–19. The result holds the final values of n' and q. -/
def spread (m n' q : Nat) : Machine (Nat × Nat) := do
  if ← test 15 (n' ≥ m) then
    let q ← assign 16 (q + 1)
    writeCell 17 q m
    let n' ← assign 18 (← minus n' m)
    spread m n' q
  else return (n', q)
partial_fixpoint

/-- Lines 20–28. The result holds the new values of k and q. -/
def finish (n' q : Nat) : Machine (Nat × Nat) := do
  if ← test 20 (n' = 0) then
    let k ← assign 21 q
    return (k, q)
  else
    let k ← assign 23 (q + 1)
    if ← test 24 (n' > 1) then
      let q ← assign 25 (q + 1)
      writeCell 26 q n'
      return (k, q)
    else return (k, q)

/-- Lines 7–29, one transition. The result holds the new values of k and q. -/
def step (k q : Nat) : Machine (Nat × Nat) := do
  if (← readCell 7 q) = 2 then
    let k ← assign 8 (k + 1)
    writeCell 9 q 1
    let q ← assign 10 (← minus q 1)
    return (k, q)
  else
    let m ← minus (← readCell 12 q) 1
    let n' ← assign 13 ((← minus k q) + 1)
    writeCell 14 q m
    let (n', q) ← spread m n' q
    finish n' q

/-- The main loop, lines 6–31. -/
def mainLoop (k q : Nat) : Machine Unit := do
  if ← test 6 (q ≠ 0) then
    let (k, q) ← step k q
    let _ ← output 30 k
    mainLoop k q
  else return ()
partial_fixpoint

/-- The listing. -/
def listing (n : Nat) : Machine Unit := do
  let k ← assign 1 1
  let q ← assign 2 1
  fillOnes 2 (n - 1)
  writeCell 4 1 n
  let _ ← output 5 1
  mainLoop k q

/-- Run the listing on an array with arbitrary initial contents. -/
def run (n : Nat) (cells : Array Nat) : Option Memory :=
  (listing n ⟨cells, []⟩).map (·.2)

/-- The rest of an iteration from line 15 onwards, followed by the rest of the main loop. -/
def resume (m n' q : Nat) : Machine Unit := do
  let (n', q) ← spread m n' q
  let (k, q) ← finish n' q
  let _ ← output 30 k
  mainLoop k q

theorem mainLoop_halt (k : Nat) (s : Memory) :
    mainLoop k 0 s = some ((), ⟨s.cells, .test 6 false :: s.newest⟩) := by
  rw [mainLoop]
  simp

/-- The special case for a last non-1 part equal to 2, lines 6–10 and 30. -/
def twoOps (i : Nat) (parts : List Nat) : List Op :=
  [.test 6 true, .read 7 i 2, .assign 8, .write 9 i 1, .assign 10, .output 30 parts]

theorem mainLoop_two (front : List Nat) (r s : Nat) (hr : s + 1 ≤ r) (spare : List Nat)
    (log : List Op) :
    mainLoop (front.length + 1 + s) (front.length + 1)
        ⟨(front ++ 2 :: (List.replicate r 1 ++ spare)).toArray, log⟩ =
      mainLoop (front.length + (s + 2)) front.length
        ⟨(front ++ 1 :: (List.replicate r 1 ++ spare)).toArray,
          (twoOps (front.length + 1) (front ++ List.replicate (s + 2) 1)).reverse ++ log⟩ := by
  obtain ⟨u, rfl⟩ : ∃ u, r = s + 1 + u := ⟨r - (s + 1), by omega⟩
  have cells : front ++ 1 :: (List.replicate (s + 1 + u) 1 ++ spare) =
      (front ++ List.replicate (s + 2) 1) ++ (List.replicate u 1 ++ spare) := by
    rw [← List.cons_append, ← List.replicate_succ, show s + 1 + u + 1 = (s + 2) + u by omega,
      List.append_assoc, ← List.append_assoc (List.replicate (s + 2) 1), ← List.replicate_add]
  have out := output_at 30 (front ++ List.replicate (s + 2) 1) (List.replicate u 1 ++ spare)
    (.assign 10 :: .write 9 (front.length + 1) 1 :: .assign 8 ::
      .read 7 (front.length + 1) 2 :: .test 6 true :: log)
  rw [← cells, List.length_append, List.length_replicate] at out
  conv_lhs => rw [mainLoop]
  simp [step, read_at, write_at, minus_run (show 1 ≤ front.length + 1 by omega),
    show front.length + 1 + s + 1 = front.length + (s + 2) by omega, out, twoOps]

/-- The head of the general case, lines 6–14. -/
def generalOps (i v : Nat) : List Op :=
  [.test 6 true, .read 7 i v, .read 12 i v, .assign 13, .write 14 i (v - 1)]

theorem mainLoop_general (front : List Nat) (v s : Nat) (hv : 3 ≤ v) (spare : List Nat)
    (log : List Op) :
    mainLoop (front.length + 1 + s) (front.length + 1) ⟨(front ++ v :: spare).toArray, log⟩ =
      resume (v - 1) (s + 1) (front.length + 1) ⟨(front ++ (v - 1) :: spare).toArray,
        (generalOps (front.length + 1) v).reverse ++ log⟩ := by
  rw [mainLoop, resume]
  simp [step, read_at, write_at, show v ≠ 2 by omega, minus_run (show 1 ≤ v by omega),
    minus_run (show front.length + 1 ≤ front.length + 1 + s by omega), generalOps,
    Option.bind_assoc]

/-! ## The block invariant -/

/-- Relations between the line frequencies of a block. The number e is 1 when the block starts
at line 15 instead of line 6, and c is the decrease of q over the block. The number of
compositions containing a 2 from which the block moves on is `two`. All relations are linear,
so they add up when blocks are joined. -/
structure BlockCounts (e c : Int) (two : Nat) (ops : List Op) : Prop where
  iterations : (freq ops 6 : Int) + e = freq ops 30
  branch : freq ops 7 = freq ops 10 + freq ops 14
  special : freq ops 8 = freq ops 10 ∧ freq ops 9 = freq ops 10
  general : freq ops 12 = freq ops 14 ∧ freq ops 13 = freq ops 14
  head : freq ops 6 = freq ops 7
  spreadTest : (freq ops 15 : Int) = freq ops 16 + freq ops 14 + e
  spreadBody : freq ops 17 = freq ops 16 ∧ freq ops 18 = freq ops 16
  finishTest : (freq ops 20 : Int) = freq ops 14 + e
  finishBranch : freq ops 21 + freq ops 23 = freq ops 20 ∧ freq ops 24 = freq ops 23
  part : freq ops 26 = freq ops 25
  cursor : (freq ops 16 : Int) + freq ops 25 + c = freq ops 10
  twos : freq ops 10 = two
  visits : freq ops 30 = (outputs ops).length
  initialise : freq ops 1 = 0 ∧ freq ops 2 = 0 ∧ freq ops 3 = 0 ∧ freq ops 4 = 0 ∧ freq ops 5 = 0
  reads : reads ops = freq ops 7 + freq ops 12
  raw : writes ops = writesOutside [3, 4] ops
  writes : writesOutside [3, 4] ops = freq ops 9 + freq ops 14 + freq ops 17 + freq ops 26

theorem BlockCounts.append {e c e' c' : Int} {two two' : Nat} {a b : List Op}
    (ha : BlockCounts e c two a) (hb : BlockCounts e' c' two' b) :
    BlockCounts (e + e') (c + c') (two + two') (a ++ b) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hb
  constructor
  case visits => simp [a13, b13]
  all_goals simp only [freq_append, reads_append, writes_append, writesOutside_append]; omega

theorem counts_two (i : Nat) (parts : List Nat) : BlockCounts 0 1 1 (twoOps i parts) := by
  constructor <;> simp [twoOps, Op.line, Op.isRead, Op.isWrite, outputs]

theorem counts_general (i v : Nat) : BlockCounts (-1) 0 0 (generalOps i v) := by
  constructor <;> simp [generalOps, Op.line, Op.isRead, Op.isWrite, outputs]

/-- One iteration of the loop on lines 15–19. -/
def spreadOps (i m : Nat) : List Op := [.test 15 true, .assign 16, .write 17 i m, .assign 18]

theorem counts_spread (i m : Nat) : BlockCounts 0 (-1) 0 (spreadOps i m) := by
  constructor <;> simp [spreadOps, Op.line, Op.isRead, Op.isWrite, outputs]

theorem twos_two (t : Nat) (ht : 2 ≤ t) : twos (descs (t - 2) 2) + 1 = twos (descs t 2) := by
  rw [twos_descs t 2 ht (by omega)]
  by_cases h : 2 ≤ t - 2
  · rw [twos_descs (t - 2) 2 h (by omega), P_step (n := t - 2) (m := 2) (by omega) h, P_one]
  · obtain h | h : t - 2 = 0 ∨ t - 2 = 1 := by omega
    · rw [h]; simp [twos]
    · rw [h, P_above (n := 1) (m := 2) (by omega), P_one]
      simp [twos, descs_above (n := 1) (m := 2) (by omega), descs_one]

/-- The outputs of a block are `front` followed by the listed compositions. -/
def Visits (front : List Nat) (L : List (List Nat)) (ops : List Op) : Prop :=
  outputs ops = L.map (front ++ ·)

theorem Visits.append {front : List Nat} {K L : List (List Nat)} {a b : List Op}
    (ha : Visits front K a) (hb : Visits front L b) : Visits front (K ++ L) (a ++ b) := by
  simp only [Visits] at *
  rw [outputs_append, ha, hb, List.map_append]

/-- The state at line 6 with last non-1 part v ≥ 2 and total t from v on. All compositions
below it are visited and q moves one place to the left. The hypothesis `general` is the block
started by the first write of the general case. -/
theorem step_block (front spare : List Nat) (v t r : Nat) (hv : 2 ≤ v) (hvt : v ≤ t)
    (hr : t ≤ r + 1) (log : List Op)
    (general : 3 ≤ v → ∀ log, ∃ ops,
      resume (v - 1) (t - (v - 1)) (front.length + 1)
          ⟨(front ++ (v - 1) :: (List.replicate r 1 ++ spare)).toArray, log⟩ =
        mainLoop (front.length + t) front.length
          ⟨(front ++ 1 :: (List.replicate r 1 ++ spare)).toArray, ops.reverse ++ log⟩ ∧
      Visits front (descs t (v - 1)) ops ∧ BlockCounts 1 1 (twos (descs t (v - 1))) ops) :
    ∃ ops, mainLoop (front.length + 1 + (t - v)) (front.length + 1)
          ⟨(front ++ v :: (List.replicate r 1 ++ spare)).toArray, log⟩ =
        mainLoop (front.length + t) front.length
          ⟨(front ++ 1 :: (List.replicate r 1 ++ spare)).toArray, ops.reverse ++ log⟩ ∧
      Visits front (descs t (v - 1)) ops ∧
      BlockCounts 0 1 (twos (descs t (v - 1)) + if v = 2 then 1 else 0) ops := by
  by_cases h2 : v = 2
  · subst h2
    refine ⟨twoOps (front.length + 1) (front ++ List.replicate t 1), ?_, ?_, ?_⟩
    · have := mainLoop_two front r (t - 2) (by omega) spare log
      rwa [show t - 2 + 2 = t by omega] at this
    · simp [Visits, outputs, twoOps, descs_one]
    · rw [twos_one]; exact counts_two _ _
  · obtain ⟨ops, eq, vis, cnt⟩ := general (by omega) ((generalOps (front.length + 1) v).reverse ++ log)
    refine ⟨generalOps (front.length + 1) v ++ ops, ?_, ?_, ?_⟩
    · rw [mainLoop_general front v (t - v) (by omega),
        show t - v + 1 = t - (v - 1) by omega, eq]
      simp
    · have := Visits.append (front := front) (K := []) (a := generalOps (front.length + 1) v)
        (by simp [Visits, outputs, generalOps]) vis
      simpa using this
    · have := (counts_general (front.length + 1) v).append cnt
      simpa [h2] using this

/-- Both block invariants. All cells after the live parts hold 1.

The first part starts at line 15 with remaining total t after `front`. Execution visits `front`
followed by each descending composition of t with parts at most m, and returns to line 6 with
the array as it was. The second part starts after one copy of m has already been written. -/
theorem blocks (t : Nat) :
    (∀ m, 2 ≤ m → ∀ (front spare : List Nat) (r : Nat) (log : List Op), t ≤ r →
      ∃ ops, resume m t front.length ⟨(front ++ (List.replicate r 1 ++ spare)).toArray, log⟩ =
          mainLoop (front.length + t) front.length
            ⟨(front ++ (List.replicate r 1 ++ spare)).toArray, ops.reverse ++ log⟩ ∧
        Visits front (descs t m) ops ∧ BlockCounts 1 0 (twos (descs t m)) ops) ∧
    (∀ m, 2 ≤ m → m ≤ t → ∀ (front spare : List Nat) (r : Nat) (log : List Op), t ≤ r + 1 →
      ∃ ops, resume m (t - m) (front.length + 1)
            ⟨(front ++ m :: (List.replicate r 1 ++ spare)).toArray, log⟩ =
          mainLoop (front.length + t) front.length
            ⟨(front ++ 1 :: (List.replicate r 1 ++ spare)).toArray, ops.reverse ++ log⟩ ∧
        Visits front (descs t m) ops ∧ BlockCounts 1 1 (twos (descs t m)) ops) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have second : ∀ m, 2 ≤ m → m ≤ t → ∀ (front spare : List Nat) (r : Nat) (log : List Op),
        t ≤ r + 1 → ∃ ops, resume m (t - m) (front.length + 1)
            ⟨(front ++ m :: (List.replicate r 1 ++ spare)).toArray, log⟩ =
          mainLoop (front.length + t) front.length
            ⟨(front ++ 1 :: (List.replicate r 1 ++ spare)).toArray, ops.reverse ++ log⟩ ∧
        Visits front (descs t m) ops ∧ BlockCounts 1 1 (twos (descs t m)) ops := by
      intro m
      induction m with
      | zero => omega
      | succ m ihm =>
        intro hm hmt front spare r log hr
        obtain ⟨o1, r1, v1, c1⟩ := (ih (t - (m + 1)) (by omega)).1 (m + 1) hm (front ++ [m + 1])
          spare r log (by omega)
        obtain ⟨o2, r2, v2, c2⟩ := step_block front spare (m + 1) t r hm hmt hr (o1.reverse ++ log)
          (fun h log => ihm (by omega) (by omega) front spare r log hr)
        refine ⟨o1 ++ o2, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton, List.append_assoc,
            List.singleton_append] at r1
          rw [r1, r2]
          simp
        · rw [descs_step (by omega) hmt]
          refine Visits.append ?_ v2
          rw [Visits, v1, List.map_map]
          congr 1
          funext p
          simp
        · have := c1.append c2
          rw [descs_step (by omega) hmt, twos_append]
          by_cases h2 : m + 1 = 2
          · obtain rfl : m = 1 := by omega
            have e := twos_two t (by omega)
            rw [twos_map_two]
            have one : twos (descs t 1) = 0 := twos_one t
            rw [descs_step (by omega) hmt, twos_append, twos_map_two] at e
            simp only [Nat.reduceAdd, Nat.add_one_sub_one, one, ↓reduceIte] at this e ⊢
            rw [show (descs (t - 2) 2).length + 0 = twos (descs (t - 2) 2) + (0 + 1) by omega]
            exact this
          · rw [twos_map_cons h2]
            simpa [h2] using this
    refine ⟨?_, second⟩
    intro m hm front spare r log hr
    by_cases h : m ≤ t
    · obtain ⟨u, rfl⟩ : ∃ u, r = u + 1 := ⟨r - 1, by omega⟩
      obtain ⟨o, eq, vis, cnt⟩ := second m hm h front spare u
        ((spreadOps (front.length + 1) m).reverse ++ log) (by omega)
      refine ⟨spreadOps (front.length + 1) m ++ o, ?_, ?_, ?_⟩
      · have first : resume m t front.length
              ⟨(front ++ (List.replicate (u + 1) 1 ++ spare)).toArray, log⟩ =
            resume m (t - m) (front.length + 1)
              ⟨(front ++ m :: (List.replicate u 1 ++ spare)).toArray,
                (spreadOps (front.length + 1) m).reverse ++ log⟩ := by
          rw [resume, spread, resume]
          simp [h, List.replicate_succ, write_at, minus_run h, spreadOps]
        rw [first, eq]
        simp [List.replicate_succ]
      · have := Visits.append (front := front) (K := []) (a := spreadOps (front.length + 1) m)
          (by simp [Visits, outputs, spreadOps]) vis
        simpa using this
      · simpa using (counts_spread (front.length + 1) m).append cnt
    · rw [descs_above (n := t) (m := m) (by omega)]
      by_cases h0 : t = 0
      · subst h0
        refine ⟨[.test 15 false, .test 20 true, .assign 21, .output 30 front], ?_, ?_, ?_⟩
        · have out := output_at 30 front (List.replicate r 1 ++ spare)
          rw [resume, spread]
          simp [show m ≠ 0 by omega, finish, out]
        · simp [Visits, outputs]
        · constructor <;> simp [twos, Op.line, Op.isRead, Op.isWrite, outputs]
      · obtain ⟨u, rfl⟩ : ∃ u, r = u + 1 := ⟨r - 1, by omega⟩
        by_cases h1 : t = 1
        · subst h1
          refine ⟨[.test 15 false, .test 20 false, .assign 23, .test 24 false,
            .output 30 (front ++ [1])], ?_, ?_, ?_⟩
          · have out := output_at 30 (front ++ [1]) (List.replicate u 1 ++ spare)
            simp at out
            rw [resume, spread]
            simp [show ¬ m ≤ 1 by omega, finish, List.replicate_succ, out]
          · simp [Visits, outputs, descs_one]
          · constructor <;> simp [twos, descs_one, Op.line, Op.isRead, Op.isWrite, outputs]
        · have out := output_at 30 (front ++ [t]) (List.replicate u 1 ++ spare)
          simp at out
          obtain ⟨o, eq, vis, cnt⟩ := step_block front spare t t u (by omega) (by omega)
            (by omega) (.output 30 (front ++ [t]) :: .write 26 (front.length + 1) t ::
              .assign 25 :: .test 24 true :: .assign 23 :: .test 20 false :: .test 15 false :: log)
            (fun _ log => second (t - 1) (by omega) (by omega) front spare u log (by omega))
          have lead : BlockCounts 1 (-1) 0 [.test 15 false, .test 20 false, .assign 23,
              .test 24 true, .assign 25, .write 26 (front.length + 1) t,
              .output 30 (front ++ [t])] := by
            constructor <;> simp [Op.line, Op.isRead, Op.isWrite, outputs]
          refine ⟨[.test 15 false, .test 20 false, .assign 23, .test 24 true, .assign 25,
            .write 26 (front.length + 1) t, .output 30 (front ++ [t])] ++ o, ?_, ?_, ?_⟩
          · have first : resume m t front.length
                  ⟨(front ++ (List.replicate (u + 1) 1 ++ spare)).toArray, log⟩ =
                mainLoop (front.length + 1) (front.length + 1)
                  ⟨(front ++ t :: (List.replicate u 1 ++ spare)).toArray,
                    .output 30 (front ++ [t]) :: .write 26 (front.length + 1) t :: .assign 25 ::
                      .test 24 true :: .assign 23 :: .test 20 false :: .test 15 false :: log⟩ := by
              rw [resume, spread]
              simp [show ¬ m ≤ t by omega, finish, h0, show 1 < t by omega, List.replicate_succ,
                write_at, out]
            simp only [Nat.sub_self, Nat.add_zero] at eq
            rw [first, eq]
            simp [List.replicate_succ]
          · rw [descs_self (by omega)]
            exact Visits.append (K := [[t]]) (by simp [Visits, outputs]) vis
          · have e : twos (descs t t) = 0 + (twos (descs t (t - 1)) + if t = 2 then 1 else 0) := by
              rw [descs_self (by omega), twos, List.countP_cons, twos]
              simp [eq_comm]
            rw [e]
            exact lead.append cnt

/-! ## The whole run -/

/-- The operations of line 3. -/
def onesOps (i : Nat) : Nat → List Op
  | 0 => []
  | j + 1 => .write 3 i 1 :: onesOps (i + 1) j

theorem freq_onesOps (i j line : Nat) :
    freq (onesOps i j) line = if line = 3 then j else 0 := by
  induction j generalizing i with
  | zero => simp [onesOps]
  | succ j ih =>
    by_cases h : line = 3
    · subst h; simp [onesOps, ih, Op.line]
    · simp [onesOps, ih, Op.line, h, eq_comm (b := line)]

theorem reads_onesOps (i j : Nat) : reads (onesOps i j) = 0 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simp [onesOps, ih, Op.isRead]

theorem writes_onesOps (i j : Nat) : writes (onesOps i j) = j := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simp [onesOps, ih, Op.isWrite]

theorem writesOutside_onesOps (i j : Nat) : writesOutside [3, 4] (onesOps i j) = 0 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simp [onesOps, ih, Op.line]

theorem outputs_onesOps (i j : Nat) : outputs (onesOps i j) = [] := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simpa [onesOps, outputs] using ih (i + 1)

theorem fillOnes_run (j : Nat) : ∀ (front spare : List Nat) (log : List Op), j ≤ spare.length →
    fillOnes (front.length + 1) j ⟨(front ++ spare).toArray, log⟩ =
      some ((), ⟨(front ++ (List.replicate j 1 ++ spare.drop j)).toArray,
        (onesOps (front.length + 1) j).reverse ++ log⟩) := by
  induction j with
  | zero => intro front spare log _; simp [fillOnes, onesOps]
  | succ j ih =>
    intro front spare log h
    obtain ⟨c, spare, rfl⟩ : ∃ c rest, spare = c :: rest :=
      List.exists_cons_of_length_pos (by omega)
    have next := ih (front ++ [1]) spare (.write 3 (front.length + 1) 1 :: log)
      (by simpa using h)
    simp at next
    simp [fillOnes, write_at, next, onesOps, List.replicate_succ]

/-- The frequency of every executed line and the read and write totals, for a run which visits
c compositions, of which w contain a 2. The equations avoid truncated subtraction. Lines 11,
19, 22, 27, 28, 29 and 31 execute nothing. -/
structure Frequencies (n c w : Nat) (log : List Op) : Prop where
  initialise : freq log 1 = 1 ∧ freq log 2 = 1 ∧ freq log 3 + 1 = n ∧ freq log 4 = 1 ∧
    freq log 5 = 1
  mainTest : freq log 6 = c
  branch : freq log 7 + 1 = c
  special : freq log 8 = w ∧ freq log 9 = w
  decrement : freq log 10 = w
  general : freq log 12 + w + 1 = c ∧ freq log 13 + w + 1 = c ∧ freq log 14 + w + 1 = c
  spreadTest : freq log 15 + w + 1 = freq log 16 + c
  spreadBody : freq log 17 = freq log 16 ∧ freq log 18 = freq log 16
  finishTest : freq log 20 + w + 1 = c
  finishBranch : freq log 21 + freq log 23 + w + 1 = c ∧ freq log 24 = freq log 23
  part : freq log 26 = freq log 25
  increments : freq log 16 + freq log 25 + 1 = w
  visit : freq log 30 + 1 = c
  reads : reads log + w + 2 = 2 * c
  mainWrites : writesOutside [3, 4] log + 2 = c + w
  writes : writes log + 2 = c + w + n

/-- For n ≥ 2, AccelDesc halts on any array with at least n cells. It visits the descending
compositions of n in reverse lexicographic order, and its log has the stated frequencies. -/
theorem run_exact {n : Nat} (hn : 2 ≤ n) (cells : Array Nat) (hsize : n ≤ cells.size) :
    ∃ final, run n cells = some final ∧ outputs final.log = descs n n ∧
      final.cells.size = cells.size ∧
      Frequencies n (partitionCount n) (partitionCount ((n : Int) - 2)) final.log := by
  obtain ⟨l⟩ := cells
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, l = c :: rest :=
    List.exists_cons_of_length_pos (by simp at hsize; omega)
  simp at hsize
  have init := fillOnes_run (n - 1) [c] rest [.assign 2, .assign 1] (by omega)
  have w := write_at 4 n c [] (List.replicate (n - 1) 1 ++ rest.drop (n - 1))
  have out := output_at 5 [n] (List.replicate (n - 1) 1 ++ rest.drop (n - 1))
  obtain ⟨ops, eq, vis, cnt⟩ := step_block [] (rest.drop (n - 1)) n n (n - 1) hn (by omega)
    (by omega) (.output 5 [n] :: .write 4 1 n :: ((onesOps 2 (n - 1)).reverse ++
      [.assign 2, .assign 1]))
    (fun _ log => (blocks n).2 (n - 1) (by omega) (by omega) [] _ (n - 1) log (by omega))
  simp at init w out eq
  have vis : outputs ops = descs n (n - 1) := by simpa [Visits] using vis
  have count : (outputs ops).length + 1 = partitionCount n := by
    rw [vis, ← P_self, P, descs_self (by omega)]; rfl
  have two : twos (descs n (n - 1)) + (if n = 2 then 1 else 0) =
      partitionCount ((n : Int) - 2) := by
    rw [← twos_in_partitions hn, descs_self (by omega), twos, twos, List.countP_cons]
    simp [eq_comm]
  rw [two] at cnt
  generalize partitionCount ((n : Int) - 2) = p2 at cnt ⊢
  generalize partitionCount (n : Int) = p0 at count ⊢
  have o3 := outputs_onesOps 2 (n - 1)
  refine ⟨⟨(1 :: (List.replicate (n - 1) 1 ++ rest.drop (n - 1))).toArray, (.assign 1 ::
    .assign 2 :: (onesOps 2 (n - 1) ++ .write 4 1 n :: .output 5 [n] ::
      (ops ++ [Op.test 6 false]))).reverse⟩, ?_, ?_, by simp; omega, ?_⟩
  · simp [run, listing, init, w, out, eq, mainLoop_halt]
  · rw [descs_self (by omega), ← vis]
    simp only [outputs] at o3
    simp [Memory.log, outputs, o3]
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := cnt
    rw [Memory.log, List.reverse_reverse]
    constructor <;> simp [freq_onesOps, reads_onesOps, writes_onesOps, writesOutside_onesOps,
      Op.line, Op.isRead, Op.isWrite] <;> omega

section
variable {n : Nat} (hn : 2 ≤ n) (cells : Array Nat) (hsize : n ≤ cells.size)
include hn hsize

/-- AccelDesc visits every descending composition of n once, in reverse lexicographic order. -/
theorem correct :
    ∃ final, run n cells = some final ∧ (∀ p, p ∈ outputs final.log ↔ IsDescending n p) ∧
      (outputs final.log).Pairwise (fun a b => List.Lex (· < ·) b a) ∧
      (outputs final.log).Nodup ∧ (outputs final.log).length = partitionCount n := by
  obtain ⟨final, eq, vis, _⟩ := run_exact hn cells hsize
  refine ⟨final, eq, ?_⟩
  rw [vis]
  exact ⟨fun p => (isDescending_iff_mem n p).symm, descs_pairwise n n, descs_nodup n n, P_self n⟩

/-- `lem-freq-alg-accel-desc-q=q-1`, lines 2666–2675. -/
theorem freq_decrement :
    ∃ final, run n cells = some final ∧ freq final.log 10 = partitionCount ((n : Int) - 2) := by
  obtain ⟨final, eq, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, f.decrement⟩

/-- `lem-freq-alg-accel-desc-q=q+1-e+freq-alg-accel-desc-q=q+1-p`, lines 2677–2690. -/
theorem freq_increments :
    ∃ final, run n cells = some final ∧
      freq final.log 16 + freq final.log 25 = partitionCount ((n : Int) - 2) - 1 := by
  obtain ⟨final, eq, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, by have := f.increments; omega⟩

/-- `the-trs-alg-accel-desc`, lines 2699–2710. -/
theorem total_reads :
    ∃ final, run n cells = some final ∧
      reads final.log = 2 * partitionCount n - partitionCount ((n : Int) - 2) - 2 := by
  obtain ⟨final, eq, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, by have := f.reads; omega⟩

/-- `the-tws-alg-accel-desc`, lines 2712–2727, excluding the initialisation on lines 3 and 4.
The second count includes their n writes. -/
theorem total_writes :
    ∃ final, run n cells = some final ∧
      writesOutside [3, 4] final.log = partitionCount n + partitionCount ((n : Int) - 2) - 2 ∧
      writes final.log = partitionCount n + partitionCount ((n : Int) - 2) + n - 2 := by
  obtain ⟨final, eq, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, by have := f.mainWrites; omega, by have := f.writes; omega⟩

end

/-! ## The case n = 1 -/

/-- With m = 0 the loop on lines 15–19 runs until q leaves the array. -/
theorem spread_zero (fuel : Nat) : ∀ (n' q : Nat) (s : Memory), s.cells.size ≤ q + fuel →
    spread 0 n' q s = none := by
  induction fuel with
  | zero =>
    intro n' q s h
    rw [spread]
    simp [writeCell, show ¬ q + 1 ≤ s.cells.size by omega]
  | succ fuel ih =>
    intro n' q s h
    rw [spread]
    by_cases hq : q + 1 ≤ s.cells.size
    · simp [writeCell, hq, minus_run (Nat.zero_le n')]
      exact ih _ _ _ (by simp; omega)
    · simp [writeCell, hq]

/-- Erratum witness for line 2588. For n = 1 the listing has no halting run on any array. -/
theorem run_one (cells : Array Nat) : run 1 cells = none := by
  obtain ⟨l⟩ := cells
  cases l with
  | nil => simp [run, listing, fillOnes, writeCell]
  | cons c rest =>
    have w := write_at 4 1 c [] rest
    have out := output_at 5 [1] rest
    have r := read_at (v := 1) (front := []) (spare := rest)
    have w' := write_at 14 0 1 [] rest
    simp at w out r w'
    simp [run, listing, fillOnes, w, out]
    rw [mainLoop]
    simp [step, r, w', minus_run (Nat.le_refl 1), spread_zero (rest.length + 1) _ _ _ _]

end Thesis.AccelDesc
