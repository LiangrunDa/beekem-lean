module

public import Proofs.BeeKEM.Security.PhaseLearningColorFamily
public import Proofs.BeeKEM.Security.PhaseCostTeachIdentity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling)
open Pack.Labeling (Site Limits Palette Buckets)
open Pack.Meter (Slicer)
open HeldOut (Trace)
open Cost (Tick ViewBound scanBound scan_poly)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (close close_value closeBound close_steps close_poly)
open Teach.Meter (Code Grouping)
open Lottery.AddressSampler (rank encode encode_value encode_steps)

variable {m q d W p : Nat}

theorem least_eq (v : Trace m) :
    Common.least q (Common.all m) v = Learning.least q v := by
  refine congrArg₂ Mask.mk (funext fun x ↦ ?_) (funext fun j ↦ ?_)
  · change (Common.least q (Common.all m) v).initial x = (Learning.least q v).initial x
    rw [Bool.eq_iff_iff]
    simp only [Common.least_initial,Learning.initial_iff,Learning.Needed,
      rosterLeast_initial]
  change (Common.least q (Common.all m) v).row j = (Learning.least q v).row j
  rw [Bool.eq_iff_iff]
  simp only [Common.least_row,Learning.row_iff,Learning.Needed,rosterLeast_row]

variable (watch : Vector (Coord m q) d)

def group : Grouping m q (2 ^ d) where
  pos := by positivity
  group := Labeling.fingerprint (Common.all m) (fun i : Fin d ↦ watch[i.val])
  run v :=
    let mask := close q v
    let flags := Cost.Path.table fun i : Fin d ↦ ⟨value mask.value watch[i.val],6⟩
    let r := encode flags.value
    ⟨r.value,mask.steps+flags.steps+r.steps+3⟩
  correct v := by simp only [table_value,encode_value,close_value,Labeling.fingerprint,least_eq]
  stable _ _ h := by simp only [Labeling.fingerprint,least_eq,h.least_eq]

def groupCost (m q d : Nat) := closeBound m q (q+1) + fillBound d 6 + (8*d+2) + 3

theorem group_within : (group watch).Within (groupCost m q d) := by
  intro v len views
  simp only [group,encode_steps]
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_right _ (8*d+2)
  apply Nat.add_le_add (close_steps q v len views)
  apply table_steps
  intro i
  exact le_rfl

theorem group_poly {m q d : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pd : PolyBound d) : PolyBound (fun z ↦ groupCost (m z) (q z) (d z)) :=
  (((close_poly pm pq (pq.add (PolyBound.const 1))).add (fill_poly pd (PolyBound.const 6))).add
    (((PolyBound.const 8).mul pd).add (PolyBound.const 2))).add (PolyBound.const 3)

variable {F : Feature m q W}

def signalCode (D : Feature.Program F) :
    Code (signals F (fun i : Fin d ↦ watch[i.val])) :=
  (group watch).code D

theorem signalCode_within {D : Feature.Program F} (cheap : D.Within p) :
    (signalCode watch D).Within (groupCost m q d + p + 1) :=
  Grouping.code_within (group_within watch) cheap

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color
