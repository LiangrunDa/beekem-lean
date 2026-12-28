module

public import Proofs.BeeKEM.Security.SelectCostLeast
public import Proofs.BeeKEM.Security.GeneralSelectBoundary

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log

open Cost (Tick collect collect_mem collect_length collect_steps scanBound scan_poly
  every every_steps ViewBound)

variable {m q N : Nat} (M : Mask m q) (g : DAG) (r : Tables m)
    (qs : List (Query (User m))) (k : Nat) (i : Slot q) (x : User m) (s : View)

def rowCuts : Tick (List Nat) :=
  let rows := collect (fun j : Slot q ↦
    let up := rotated r x (j.val+1)
    ⟨if M.row j = true ∧ j.val+1 ∈ s ∧ up.value = true then some (j.val+1) else none,
      up.steps + 8⟩) (List.finRange (q+1))
  ⟨rows.value, rows.steps + 3*(q+1) + 1⟩

theorem rowCuts_value :
    (rowCuts M (records qs) x s).value.toFinset =
      (Finset.univ.filter fun j : Slot q ↦ M.row j = true ∧ j.val+1 ∈ s ∧
        (x,j.val+1) ∈ Scan.updates qs).image fun j ↦ j.val+1 := by
  ext e
  simp only [rowCuts, List.mem_toFinset, collect_mem, List.mem_finRange, true_and, rotated_value,
    decide_eq_true_eq, records, Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
  apply exists_congr
  intro j
  split <;> simp_all

theorem rowCuts_length : (rowCuts M r x s).value.length ≤ q+1 :=
  (collect_length _ _).trans List.length_finRange.le

def rowCutsBound (q N : Nat) := testBound (q+1) (scanBound N 3 + 8)

theorem rowCuts_steps (ok : Fits r N) :
    (rowCuts M r x s).steps ≤ rowCutsBound q N := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add_right _ (3*(q+1))
  apply collect_steps List.length_finRange.le
  exact fun j _ ↦ Nat.add_le_add_right (rotated_steps r x _ ok) 8

def cuts : Tick (List Nat) :=
  let rows := rowCuts M r x s
  if M.initial x then
    let extra := lastAdd r s x
    ⟨extra.value :: rows.value, rows.steps + extra.steps + 4⟩
  else ⟨rows.value, rows.steps + 2⟩

theorem cuts_value :
    (cuts (least g qs i) (records qs) x s).value.toFinset = Timing.boundaries g qs i x s := by
  simp only [cuts, Timing.boundaries]
  split <;> simp only [rowCuts_value, List.toFinset_cons, lastAdd_value]

theorem cuts_length : (cuts M r x s).value.length ≤ q+2 := by
  have len := rowCuts_length M r x s
  simp only [cuts]
  split <;> simp only [List.length_cons] <;> omega

def cutsBound (q N : Nat) := rowCutsBound q N + addBound N + 4

theorem cuts_steps (ok : Fits r N) (cap : s.card ≤ N) :
    (cuts M r x s).steps ≤ cutsBound q N := by
  have base := rowCuts_steps M r x s ok
  simp only [cuts, cutsBound]
  split
  · exact Nat.add_le_add_right (Nat.add_le_add base (lastAdd_steps r s x ok cap)) 4
  · dsimp only
    omega

def checkCut : Tick Bool :=
  let points := cuts M r x s
  let edge := maximum points.value
  let count := later r s x edge.value
  ⟨decide (points.value ≠ [] → k ≤ count.value), points.steps + edge.steps + count.steps + 5⟩

theorem checkCut_value :
    (checkCut (least g qs i) (records qs) k x s).value =
      let points := Timing.boundaries g qs i x s
      decide (points.Nonempty → k ≤ Scan.later qs s x (points.sup id)) := by
  rw [Bool.eq_iff_iff]
  simp only [checkCut, decide_eq_true_eq, later_value, maximum_value,
    ← List.toFinset_nonempty_iff, cuts_value]

def checkCutBound (q N : Nat) := cutsBound q N + ((q+2)*3+1) + laterBound N + 5

theorem checkCut_steps (ok : Fits r N) (cap : s.card ≤ N) :
    (checkCut M r k x s).steps ≤ checkCutBound q N := by
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add _ (later_steps r s x _ ok cap)
  apply Nat.add_le_add (cuts_steps M r x s ok cap)
  exact (maximum_steps _).trans (Nat.add_le_add_right (Nat.mul_le_mul_right 3
    (cuts_length M r x s)) 1)

def checkCuts : Tick Bool := every r.leaks fun z ↦ checkCut M r k z.1 z.2

theorem checkCuts_value :
    (checkCuts (least g qs i) (records qs) k).value = Timing.clears g qs k i := by
  simp only [checkCuts, every_value, checkCut_value, Timing.clears]
  rfl

def checkCutsBound (q N : Nat) := scanBound N (checkCutBound q N)

theorem checkCuts_steps (ok : Fits r N) :
    (checkCuts M r k).steps ≤ checkCutsBound q N :=
  every_steps ok.leaks fun z hz ↦ checkCut_steps M r k z.1 z.2 ok (ok.view z hz)

def clears : Tick Bool :=
  let log := extract qs
  let mask := closeMask i g log.value qs
  let pass := checkCuts mask.value log.value k
  ⟨pass.value, log.steps + mask.steps + pass.steps + 3⟩

theorem clears_value : (clears g qs k i).value = Timing.clears g qs k i := by
  simp only [clears, extract_value, closeMask_value, checkCuts_value]

def clearsBound (m q N : Nat) := extractBound N + closureBound m q N + checkCutsBound q N + 3

theorem clears_steps (len : qs.length ≤ N) (views : ViewBound qs N) :
    (clears g qs k i).steps ≤ clearsBound m q N := by
  have ok : Fits (extract qs).value N := by rw [extract_value]; exact fits len views
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add _ (checkCuts_steps _ _ _ ok)
  exact Nat.add_le_add (extract_steps len) (closeMask_steps i g _ qs len ok)

theorem checkCuts_poly {q N : Nat → Nat} (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ checkCutsBound (q z) (N z)) :=
  let one := PolyBound.const 1
  let two := PolyBound.const 2
  let three := PolyBound.const 3
  let rows := test_poly (pq.add one) ((scan_poly pn three).add (PolyBound.const 8))
  let count := scan_poly pn ((scan_poly pn three).add two)
  let add := ((count.add one).add ((pn.mul three).add one)).add one
  let points := (rows.add add).add (PolyBound.const 4)
  let max := ((pq.add two).mul three).add one
  scan_poly pn (((points.add max).add (later_poly pn)).add (PolyBound.const 5))

theorem clears_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ clearsBound (m z) (q z) (N z)) :=
  (((extract_poly pn).add (closure_poly pm pq pn)).add (checkCuts_poly pq pn)).add
    (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log
