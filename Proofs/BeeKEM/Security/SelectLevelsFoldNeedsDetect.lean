module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsPrice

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

open Finset
open Storage (rows due due_iff)
open TracePlan (required)
variable {a b : Slot q} {x y : User m} {B : Storage.Table m q}
    {M : Profile m (Reserve.big m q)} {N L : Nat}

open Cost (ViewBound scanBound scan_poly someOf someOf_true someOf_steps)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits)
open Storage (debt debt_iff debt_steps debtFee debt_poly)
variable {R : Tables m}

def blocked (k : Nat) (i : Slot q) (M : Profile m (Reserve.big m q)) (r : Tables m) :
    Tick Bool :=
  let init := someOf (List.finRange (m+1)) fun x ↦ ⟨M.initial x,2⟩
  let after := someOf (List.finRange (m+1)) fun x ↦
    someOf (List.finRange (q+1)) fun j ↦
      let due := debt r k i x j
      ⟨M.leaves.row (extend m j) && due.value,due.steps+4⟩
  ⟨init.value || after.value,init.steps+after.steps+2⟩

def detect (h k : Nat) (i : Slot q) (t : Transcript (User m)) : Tick Bool :=
  let u := BoundedProfile.least h (extend m i) t
  match u.value with
  | none => ⟨false,u.steps+2⟩
  | some M =>
    let r := extract t.log
    let w := blocked k i M r.value
    ⟨w.value,u.steps+r.steps+w.steps+4⟩

theorem detect_iff (h k : Nat) (i : Slot q) (t : Transcript (User m)) :
    (detect h k i t).value = true ↔ Locked h k i t := by
  cases eq : (BoundedProfile.least h (extend m i) t).value with
  | none => simp [detect,Locked,Free,Needs,eq]
  | some M =>
    simp only [detect,eq,extract_value,blocked,someOf_true,List.mem_finRange,true_and,
      Bool.or_eq_true,Bool.and_eq_true,debt_iff,Locked,Free,Needs,Option.some.injEq,forall_eq',
      exists_eq_left',not_forall,ne_eq,not_not]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
