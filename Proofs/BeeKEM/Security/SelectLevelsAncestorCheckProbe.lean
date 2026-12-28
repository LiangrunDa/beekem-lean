module

public import Proofs.BeeKEM.Security.SelectLevelsAncestorCheckCause

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.AncestorCheck

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Timing (counter EntryLog)
open Turns (visible atSlot)
open TracePlan (required Feasible)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits later_steps lastAdd_steps laterBound addBound later_poly)
open PrefixClock (Entry)

variable {i j : Slot q} {hh : 0 < h} {k d N : Nat} {t : Transcript (User m)}
    {x : User m} {s : View} {M : Profile m q} {R : Tables m}

open Wide.Select.Meter.Log (rotated rotated_value rotated_steps)
open Lottery.Audit (issued issued_value issued_steps issueBound)

def measureAge (R : Tables m) (x : User m) (s : View) : Option (Slot q) → Tick Nat
  | none =>
    let join := Meter.Log.lastAdd R s x
    let num := Meter.Log.later R s x join.value
    ⟨num.value,join.steps+num.steps+3⟩
  | some j => issued R s x (j.val+1)

def present (R : Tables m) (M : Profile m q) (x : User m) (s : View) :
    Option (Slot q) → Tick Bool
  | none => ⟨M.initial x,2⟩
  | some j =>
    let up := rotated R x (j.val+1)
    ⟨M.leaves.row j && decide (j.val+1 ∈ s) && up.value,up.steps+6⟩

def probe (R : Tables m) (g : DAG) (M : Profile m q) (k : Nat) (i : Slot q)
    (a : Candidate m q) : Tick Bool :=
  let x := a.1.1.1
  let s := a.1.1.2
  let on := present R M x s a.2
  let num := measureAge R x s a.2
  let b := stage R g i x s
  ⟨on.value && decide (num.value < k) && allowed a.2 b.value,
    on.steps+num.steps+b.steps+10⟩

theorem measureAge_value (t : Transcript (User m)) (x : User m) (s : View)
    (u : Option (Slot q)) : (measureAge (records t.log) x s u).value = age t x s u := by
  cases u <;> simp only [measureAge,age,Meter.Log.lastAdd_value,Meter.Log.later_value,issued_value]

theorem present_iff {u : Option (Slot q)} :
    (present (records t.log) M x s u).value = true ↔ linked M t x s u := by
  cases u with
  | none => rfl
  | some j =>
    simp only [present,linked,rotated_value,records,Bool.and_eq_true,decide_eq_true_eq,
      Scan.mem_updates,and_assoc]

theorem probe_iff {a : Candidate m q} :
    (probe (records t.log) t.dag M k i a).value = true ↔
      clash M t k a.1.1.1 a.1.1.2 a.2 ∧
      allowed a.2 (stage (records t.log) t.dag i a.1.1.1 a.1.1.2).value = true := by
  simp only [probe,Bool.and_eq_true,present_iff,decide_eq_true_eq,measureAge_value,clash]

def ageFee (N : Nat) := addBound N + laterBound N + 3 + issueBound N

def probeFee (N : Nat) := scanBound N 3 + 6 + ageFee N + stageFee N + 10

theorem measureAge_steps (ok : Meter.Log.Fits R N) (x : User m) (cap : s.card ≤ N)
    (u : Option (Slot q)) : (measureAge R x s u).steps ≤ ageFee N := by
  cases u with
  | none =>
    exact (Nat.add_le_add_right (Nat.add_le_add (lastAdd_steps _ _ _ ok cap)
      (later_steps _ _ _ _ ok cap)) 3).trans (Nat.le_add_right _ _)
  | some j => exact (issued_steps _ _ _ _ ok cap).trans (Nat.le_add_left _ _)

theorem probe_steps (ok : Meter.Log.Fits R N) (g : DAG) (M : Profile m q) (k : Nat)
    (i : Slot q) (a : Candidate m q) (mem : a.1.1 ∈ R.leaks) :
    (probe R g M k i a).steps ≤ probeFee N := by
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ?_
    (measureAge_steps ok _ (ok.view _ mem) _)) (stage_steps ok _ _ _ _)) 10
  cases a.2 with
  | none => exact (by decide : 2 ≤ 6).trans (Nat.le_add_left _ _)
  | some j => exact Nat.add_le_add_right (rotated_steps _ _ _ ok) 6

theorem age_poly {N : Nat → Nat} (pn : PolyBound N) : PolyBound (fun z ↦ ageFee (N z)) :=
  let one := PolyBound.const 1
  let two := PolyBound.const 2
  let three := PolyBound.const 3
  let lookup := scan_poly pn three
  let add := (((scan_poly pn (lookup.add two)).add one).add ((pn.mul three).add one)).add one
  let each := ((lookup.add lookup).add (PolyBound.const 4)).add two
  let issue := (((scan_poly pn each).add one).add pn).add one
  (((add.add (later_poly pn)).add three).add issue)

theorem probe_poly {N : Nat → Nat} (pn : PolyBound N) : PolyBound (fun z ↦ probeFee (N z)) :=
  ((((scan_poly pn (PolyBound.const 3)).add (PolyBound.const 6)).add
    (age_poly pn)).add (stage_poly pn)).add (PolyBound.const 10)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.AncestorCheck
