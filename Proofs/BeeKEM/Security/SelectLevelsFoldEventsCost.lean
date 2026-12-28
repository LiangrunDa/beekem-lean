module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsCheck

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

def permitFee (m q : Nat) :=
  scanBound (m+1) 2 + scanBound (q+1) (scanBound (q+1) 7) + 2

theorem permit_steps (p : Instant.Rule (User m)) (M : Mask m q) (ok : Meter.Log.Fits R (q+1)) :
    (permit p M R).steps ≤ permitFee m q := by
  unfold permit permitFee
  refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _
  · exact Cost.every_steps List.length_finRange.le fun _ _ ↦ le_rfl
  exact Cost.every_steps List.length_finRange.le fun _ _ ↦
    Cost.every_steps ok.updates fun _ _ ↦ le_rfl

def fee (m q h : Nat) :=
  BoundedProfile.fee m q h + extractBound (q+1) + permitFee m q + 4

theorem check_steps (h : Nat) (p : Instant.Rule (User m)) (i : Slot q)
    (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (check h p i t).steps ≤ fee m q h := by
  have start := BoundedProfile.least_steps h i len views
  cases eq : (BoundedProfile.least h i t).value with
  | none =>
    simp only [check,eq,fee]
    exact Nat.add_le_add ((start.trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)) (by decide : 2 ≤ 4)
  | some M =>
    simp only [check,eq,extract_value,fee]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add start (extract_steps len))
      (permit_steps _ _ (Meter.Log.fits len views))) _

theorem fee_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ fee (m z) (q z) (h z)) :=
  let n := pm.add (PolyBound.const 1)
  let r := pq.add (PolyBound.const 1)
  let two := PolyBound.const 2
  let base := ((scan_poly n two).add (scan_poly r (scan_poly r (PolyBound.const 7)))).add two
  (((BoundedProfile.poly pm pq ph).add (extract_poly r)).add base).add (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
