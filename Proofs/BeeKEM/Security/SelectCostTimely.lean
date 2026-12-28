module

public import Proofs.BeeKEM.Security.SelectCostClears
public import Proofs.BeeKEM.Security.SelectCostResidual
public import Proofs.BeeKEM.Security.PastLogWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log

open Cost (Tick ViewBound scanBound scan_poly checkBound check_poly)
open Cost.Selected (post post_steps post_iff)

variable {m q p : Nat} (k : Nat) (tr : Transcript (User m)) (f : Slot q → Tick Bool)

def inspectAt (i : Slot q) : Tick Bool :=
  let seen := position tr i
  if seen.value then
    let test := f i
    ⟨test.value, seen.steps + test.steps + 2⟩
  else ⟨true, seen.steps + 2⟩

theorem inspectAt_iff (i : Slot q) :
    (inspectAt tr f i).value = true ↔ (Screen.Marked i.val tr → (f i).value = true) := by
  rw [← position_iff tr i]
  simp only [inspectAt]
  split
  · rename_i hit
    simp only [hit, true_implies]
  · rename_i miss
    exact ⟨fun _ h ↦ (miss h).elim, fun _ ↦ rfl⟩

theorem inspectAt_steps (len : tr.log.length ≤ q+1) (each : ∀ i, (f i).steps ≤ p) (i : Slot q) :
    (inspectAt tr f i).steps ≤ positionBound q + p + 2 := by
  have seen := position_steps tr i len
  simp only [inspectAt]
  split
  · exact Nat.add_le_add_right (Nat.add_le_add seen (each i)) 2
  · exact Nat.add_le_add_right (seen.trans (Nat.le_add_right _ _)) 2

def allMarked : Tick Bool :=
  let score := post k (some tr)
  if score.value then
    let ok := testAll (q+1) (inspectAt tr f)
    ⟨ok.value, score.steps + ok.steps + 3⟩
  else ⟨true, score.steps + 2⟩

theorem allMarked_iff :
    (allMarked k tr f).value = true ↔ ∀ i, Screen.Accept k i.val tr → (f i).value = true := by
  simp only [allMarked]
  split
  · rename_i yes
    simp only [testAll_value, List.all_eq_true, List.mem_finRange, true_implies,
      inspectAt_iff, Screen.Accept, (post_iff k tr).mp yes, true_and]
  · rename_i no
    exact ⟨fun _ _ h ↦ (no ((post_iff k tr).mpr h.1)).elim, fun _ ↦ rfl⟩

def allMarkedBound (q p : Nat) :=
  checkBound (q+1) (q+1) + 2 + testBound (q+1) (positionBound q + p + 2) + 3

theorem allMarked_steps (len : tr.log.length ≤ q+1) (views : ViewBound tr.log (q+1))
    (each : ∀ i, (f i).steps ≤ p) :
    (allMarked k tr f).steps ≤ allMarkedBound q p := by
  have paid : (post k (some tr)).steps ≤ checkBound (q+1) (q+1) + 2 :=
    post_steps fun _ eq ↦ by cases eq; exact ⟨len, views⟩
  simp only [allMarked, allMarkedBound]
  split
  · exact Nat.add_le_add_right
      (Nat.add_le_add paid (testAll_steps (inspectAt_steps tr f len each))) 3
  · dsimp only
    omega

theorem allMarked_poly {q p : Nat → Nat} (pq : PolyBound q) (pp : PolyBound p) :
    PolyBound (fun z ↦ allMarkedBound (q z) (p z)) :=
  let one := PolyBound.const 1
  let two := PolyBound.const 2
  let three := PolyBound.const 3
  let n := pq.add one
  let scan := scan_poly n three
  let hit := (scan.add scan).add one
  (((check_poly n n).add two).add (test_poly n ((hit.add pp).add two))).add three

variable (q : Nat)

def timely (q k : Nat) (tr : Transcript (User m)) : Tick Bool :=
  allMarked k tr fun i : Slot q ↦
    let log := extract tr.log
    let mask := closeMask i tr.dag log.value tr.log
    let pass := timed mask.value tr.dag log.value k (i.val+1)
    ⟨pass.value, log.steps + mask.steps + pass.steps + 4⟩

theorem timely_value : (timely q k tr).value = Residual.timely q k tr := by
  rw [Bool.eq_iff_iff, Residual.timely_iff, timely, allMarked_iff]
  simp only [extract_value, closeMask_value, timed_value, Scan.timed_iff]

def timelyBound (m q : Nat) :=
  allMarkedBound q (extractBound (q+1) + closureBound m q (q+1) + timedBound m q (q+1) + 4)

theorem timely_steps (len : tr.log.length ≤ q+1) (views : ViewBound tr.log (q+1)) :
    (timely q k tr).steps ≤ timelyBound m q := by
  have ok : Fits (extract tr.log).value (q+1) := by rw [extract_value]; exact fits len views
  apply allMarked_steps _ _ _ len views
  intro i
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add _ (timed_steps _ _ _ k _ ok)
  exact Nat.add_le_add (extract_steps len) (closeMask_steps i _ _ _ len ok)

theorem timely_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ timelyBound (m z) (q z)) :=
  let n := pq.add (PolyBound.const 1)
  allMarked_poly pq ((((extract_poly n).add (closure_poly pm pq n)).add
    (timed_poly pm pq n)).add (PolyBound.const 4))

def clearAll (q k : Nat) (tr : Transcript (User m)) : Tick Bool :=
  allMarked k tr fun i : Slot q ↦ clears tr.dag tr.log k i

theorem clearAll_iff :
    (clearAll q k tr).value = true ↔
      ∀ i : Slot q, Screen.Accept k i.val tr → Timing.Cleared tr.dag tr.log k i := by
  rw [clearAll, allMarked_iff]
  simp only [clears_value, Timing.clears_iff]

theorem clearAll_value (actual : Timing.Actual tr.dag tr.log) :
    (clearAll q k tr).value = Residual.timely q k tr := by
  rw [Bool.eq_iff_iff, clearAll_iff, Residual.timely_iff]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro score
  exact Timing.cleared_iff_timed actual score.1.1 ⟨score.2.1, Nat.succ_pos _, score.2.2⟩

def uncovered (q k : Nat) (tr : Transcript (User m)) : Tick Bool :=
  (clearAll q k tr).map not

theorem uncovered_iff :
    (uncovered q k tr).value = true ↔ PastLog.Uncovered q k tr := by
  simp only [uncovered, Tick.map, Bool.not_eq_true', Bool.eq_false_iff, Ne,
    clearAll_iff, PastLog.Uncovered, PastLog.short_iff]
  push Not
  rfl

def uncoveredBound (m q : Nat) := allMarkedBound q (clearsBound m q (q+1)) + 1

theorem uncovered_steps (len : tr.log.length ≤ q+1) (views : ViewBound tr.log (q+1)) :
    (uncovered q k tr).steps ≤ uncoveredBound m q :=
  Nat.add_le_add_right
    (allMarked_steps k tr _ len views (fun i ↦ clears_steps tr.dag tr.log k i len views)) 1

theorem uncovered_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ uncoveredBound (m z) (q z)) :=
  (allMarked_poly pq (clears_poly pm pq (pq.add (PolyBound.const 1)))).add (PolyBound.const 1)

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log
