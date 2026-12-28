module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsDetect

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

def blockFee (m q : Nat) :=
  scanBound (m+1) 2 + scanBound (m+1) (scanBound (q+1) (debtFee (q+1)+4)) + 2

theorem block_steps (k : Nat) (i : Slot q) (M : Profile m (Reserve.big m q))
    (ok : Meter.Log.Fits R (q+1)) : (blocked k i M R).steps ≤ blockFee m q := by
  unfold blocked blockFee
  refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _
  · exact someOf_steps List.length_finRange.le fun _ _ ↦ le_rfl
  exact someOf_steps List.length_finRange.le fun _ _ ↦
    someOf_steps List.length_finRange.le fun x _ ↦ Nat.add_le_add_right (debt_steps ok _ _ _ x) _

def detectFee (m q h : Nat) :=
  BoundedProfile.fee m (Reserve.big m q) h + extractBound (q+1) + blockFee m q + 4

theorem detect_steps (h k : Nat) (i : Slot q)
    (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (detect h k i t).steps ≤ detectFee m q h := by
  have cap := Nat.succ_le_succ (Reserve.le_big m q)
  have start := BoundedProfile.least_steps h (extend m i) (len.trans cap)
    (fun x s mem ↦ (views x s mem).trans cap)
  cases eq : (BoundedProfile.least h (extend m i) t).value with
  | none =>
    simp only [detect,eq,detectFee]
    exact Nat.add_le_add ((start.trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)) (by decide : 2 ≤ 4)
  | some M =>
    simp only [detect,eq,extract_value,detectFee]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add start (extract_steps len))
      (block_steps _ _ _ (Meter.Log.fits len views))) _

theorem detect_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ detectFee (m z) (q z) (h z)) :=
  let n := pm.add (PolyBound.const 1)
  let r := pq.add (PolyBound.const 1)
  let two := PolyBound.const 2
  let scan := scan_poly n (scan_poly r ((debt_poly r).add (PolyBound.const 4)))
  let base := ((scan_poly n two).add scan).add two
  let big := Reserve.big_poly pm pq
  (((BoundedProfile.poly pm big ph).add (extract_poly r)).add base).add (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
