module

public import Thesis.Algorithms.RuleAscCount

@[expose] public section

namespace Thesis.RuleAsc

/-- Constructors identify listing lines and distinguish initialization from charged writes.
Indices are zero-based. Reads carry the value observed before the local update. -/
inductive Instruction where
  | initZero | initTotal (n : Nat)
  | readLast (i value : Nat) | decrement | readPrevious (i value : Nat)
  | writeInner (i value : Nat) | increment | writeFinal (i value : Nat)
  | visit (parts : List Nat)
  deriving Repr, DecidableEq

def Instruction.line : Instruction → Nat
  | .initZero => 2 | .initTotal _ => 3
  | .readLast .. => 5 | .decrement => 6 | .readPrevious .. => 7
  | .writeInner .. => 9 | .increment => 11 | .writeFinal .. => 13 | .visit _ => 14

def Instruction.event? : Instruction → Option Event
  | .writeInner i v | .writeFinal i v => some (.write i v)
  | .visit p => some (.visit p)
  | _ => none

/-- Observations at the source instructions in a successful loop-body transition. -/
def instructions : PC → List Instruction
  | .next a => match a.reverse with
    | v :: u :: rev => [.readLast (rev.length+1) v, .decrement, .readPrevious rev.length u]
    | _ => []
  | .fill p x y =>
    if x ≤ y then [.writeInner p.length x, .increment]
    else [.writeFinal p.length (x+y), .visit (p ++ [x+y])]

def runLog : Nat → PC → Option (List Instruction × PC)
  | 0, s => if (step? s).isNone then some ([],s) else none
  | fuel+1, s => match step? s with
    | none => some ([],s)
    | some (_,t) => (runLog fuel t).map fun (rest, halted) => (instructions s ++ rest, halted)

def rawLog (n fuel : Nat) := (runLog fuel (.next [0,n])).map fun (log, halted) =>
  (Instruction.initZero :: .initTotal n :: log, halted)

private theorem erase_step {s e t} (h : step? s = some (e,t)) :
    (instructions s).filterMap Instruction.event? = e := by
  cases s with
  | fill p x y =>
    by_cases hxy : x ≤ y <;> simp [step?, hxy] at h <;> simp [instructions, hxy, ← h.1, Instruction.event?]
  | next a =>
    simp only [step?] at h
    split at h <;> simp_all [instructions, Instruction.event?]

theorem erase_run (fuel : Nat) (s : PC) :
    (runLog fuel s).map (fun (l,t) => (l.filterMap Instruction.event?, t)) = run fuel s := by
  induction fuel generalizing s with
  | zero => simp only [runLog, run]; split <;> rfl
  | succ fuel ih =>
    simp only [runLog, run]
    split
    · rename_i h
      simp [h]
    · rename_i e t h
      simp only [h]
      rw [← ih t]
      cases runLog fuel t <;> simp [List.filterMap_append, erase_step h]

/-- The detailed interpreter refines the proved run at the same fuel. -/
theorem logged_run (n : Nat) (hn : 0 < n) :
    ∃ l, runLog (3 * partitionCount n - 1) (.next [0,n]) = some (l, .next [n]) ∧
      l.filterMap Instruction.event? = trace n := by
  have h := erase_run (3 * partitionCount n - 1) (.next [0,n])
  rw [run_partition_bound n hn] at h
  cases he : runLog _ _ with
  | none => rw [he] at h; contradiction
  | some pair =>
    obtain ⟨l,t⟩ := pair
    rw [he] at h
    simp at h
    exact ⟨l, by simp [h.2], h.1⟩

def frequency (l : List Instruction) (line : Nat) := (l.map Instruction.line).count line

private def atNext : PC → Nat
  | .next _ => 1
  | .fill .. => 0

private def Balanced (s t : PC) (l : List Instruction) : Prop :=
  frequency l 5 = frequency l 6 ∧ frequency l 7 = frequency l 6 ∧
  frequency l 6 + atNext t = frequency l 14 + atNext s ∧ frequency l 11 = frequency l 9 ∧
    frequency l 13 = frequency l 14

private theorem step_balance {s e t} (h : step? s = some (e,t)) :
    Balanced s t (instructions s) := by
  cases s with
  | fill p x y =>
    by_cases hxy : x ≤ y <;> simp [step?, hxy] at h <;>
      simp [Balanced, ← h.2, instructions, hxy, frequency, Instruction.line, atNext]
  | next a =>
    simp only [step?] at h
    split at h <;> simp_all [Balanced, instructions, frequency, Instruction.line, atNext]
    rw [← h.2]

private theorem run_balance (fuel : Nat) {s t : PC} {l : List Instruction}
    (h : runLog fuel s = some (l,t)) : Balanced s t l := by
  induction fuel generalizing s t l with
  | zero =>
    rw [runLog] at h
    split at h <;> simp_all [Balanced, frequency]
  | succ fuel ih =>
    rw [runLog] at h
    split at h
    · simp_all [Balanced, frequency]
    · rename_i e u hs
      cases hr : runLog fuel u with
      | none => simp [hr] at h
      | some pair =>
        obtain ⟨rest, final⟩ := pair
        simp [hr] at h
        obtain ⟨rfl, rfl⟩ := h
        have a := step_balance hs
        have b := ih hr
        simp only [Balanced, frequency, List.map_append, List.count_append] at *
        omega

private theorem project_counts (l : List Instruction) :
    writes (l.filterMap Instruction.event?) = frequency l 9 + frequency l 13 ∧
    (visits (l.filterMap Instruction.event?)).length = frequency l 14 := by
  induction l with
  | nil => decide
  | cons e l ih =>
    cases e <;> simp [frequency, Instruction.line, Instruction.event?, visits, writes,
      List.filterMap_cons] at * <;> omega

/-- Line 5 and line 7 each read p(n) times. Lines 6 and 11 execute p(n) and
p(n)−1 times respectively. The run excludes initialization. -/
theorem line_counts (n : Nat) (hn : 0 < n) :
    ∃ l, runLog (3 * partitionCount n - 1) (.next [0,n]) = some (l, .next [n]) ∧
      frequency l 5 + frequency l 7 = 2 * partitionCount n ∧
      frequency l 6 = partitionCount n ∧ frequency l 11 = partitionCount n - 1 := by
  obtain ⟨l, hr, he⟩ := logged_run n hn
  have hb := run_balance _ hr
  have hp := project_counts l
  rw [he, charged_writes n hn, visit_count n hn] at hp
  have hfinal : frequency l 13 = frequency l 14 := by
    -- Final writes and visits are adjacent in each executed finish transition.
    exact hb.2.2.2.2
  simp only [Balanced, atNext] at hb
  exact ⟨l, hr, by omega, by omega, by omega⟩

end Thesis.RuleAsc
