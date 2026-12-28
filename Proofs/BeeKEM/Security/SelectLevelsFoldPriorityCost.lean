module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriorityInspect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Instant

open Agreement
open Phase.Private.Single

open Finset
open AncestorCheck (age linked clash Report Cause Token Missing)
open TracePlan (required stale recent extra)
open Timing (EntryLog)

variable {p : Rule (User m)} {t : Transcript (User m)} {s : View} {x : User m}
    {hh : 0 < h} {i j : Slot q} {e : Nat} {a : Token m q}

namespace Priority

open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits)
open Wide.Select.Meter (first_steps first_value)
open AncestorCheck (probe probe_iff probe_steps probeFee probe_poly allowed)
variable {M : Profile m q} {R : Tables m} {N : Nat}

def lookupFee (m q : Nat) :=
  scanBound (m+1) 2 + scanBound (q+1) (scanBound (q+1) (probeFee (q+1))) +
    (m+1)*2+(q+1)*2+6

theorem lookup_steps (ok : Meter.Log.Fits R (q+1)) (g : DAG) (M : Profile m q) (i : Slot q) :
    (lookup R g M i).steps ≤ lookupFee m q := by
  unfold lookup lookupFee
  refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _) _
  apply Nat.add_le_add
  · exact first_steps List.length_finRange.le fun _ _ ↦ le_rfl
  exact first_steps List.length_finRange.le fun j _ ↦ row_steps ok g M i j

def fee (m q h : Nat) :=
  BoundedProfile.fee m q h + extractBound (q+1) + lookupFee m q + 4

theorem inspect_steps (h : Nat) (i : Slot q) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) : (inspect h i t).steps ≤ fee m q h := by
  have start := BoundedProfile.least_steps h i len views
  cases eq : (BoundedProfile.least h i t).value with
  | none =>
    simp only [inspect,eq,fee]
    exact Nat.add_le_add ((start.trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)) (by decide : 2 ≤ 4)
  | some M =>
    simp only [inspect,eq,extract_value,fee]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add start (extract_steps len))
      (lookup_steps (Meter.Log.fits len views) _ _ _)) _

theorem fee_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ fee (m z) (q z) (h z)) :=
  let n := pm.add (PolyBound.const 1)
  let r := pq.add (PolyBound.const 1)
  let two := PolyBound.const 2
  let both := (scan_poly n two).add (scan_poly r (scan_poly r (probe_poly r)))
  let cost := (((both.add (n.mul two)).add (r.mul two)).add (PolyBound.const 6))
  (((BoundedProfile.poly pm pq ph).add (extract_poly r)).add cost).add (PolyBound.const 4)

end Priority

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
