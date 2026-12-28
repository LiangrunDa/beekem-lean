module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsSafe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Instant (Permitted)
open Cost (ViewBound scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits)

variable {p : Instant.Rule (User m)} {M : Profile m q} {R : Tables m} {N : Nat}

def permit (p : Instant.Rule (User m)) (M : Mask m q) (R : Tables m) : Tick Bool :=
  let a := Cost.every (List.finRange (m+1)) fun x ↦ ⟨!M.initial x,2⟩
  let b := Cost.every (List.finRange (q+1)) fun j ↦
    Cost.every R.updates fun r ↦
      ⟨decide (M.row j = true → r.2 = j.val+1 → p r.1 (j.val+1) = true),7⟩
  ⟨a.value && b.value,a.steps+b.steps+2⟩

theorem permit_iff (p : Instant.Rule (User m)) (M : Mask m q) (t : Transcript (User m)) :
    (permit p M (records t.log)).value = true ↔ Permitted p M t := by
  simp only [permit,Cost.every_true,records,List.mem_finRange,forall_true_left,Prod.forall,
    Bool.and_eq_true,Scan.mem_updates,decide_eq_true_eq,Bool.not_eq_true',Permitted]
  refine and_congr (forall_congr' fun _ ↦ Bool.eq_false_iff) ⟨?_,?_⟩
  · intro yes l need x up
    exact yes l x _ up need rfl
  rintro yes l x _ up need rfl
  exact yes l need x up

def check (h : Nat) (p : Instant.Rule (User m)) (i : Slot q) (t : Transcript (User m)) :
    Tick Bool :=
  let out := BoundedProfile.least h i t
  match out.value with
  | none => ⟨true,out.steps+2⟩
  | some M =>
    let r := extract t.log
    let a := permit p M.leaves r.value
    ⟨a.value,out.steps+r.steps+a.steps+4⟩

theorem check_iff (h : Nat) (p : Instant.Rule (User m)) (i : Slot q) (t : Transcript (User m)) :
    (check h p i t).value = true ↔ Safe h p i t := by
  cases eq : (BoundedProfile.least h i t).value <;>
    simp [check,eq,extract_value,permit_iff,Safe]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
