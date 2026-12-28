module

public import Proofs.BeeKEM.Security.SelectLevelsAncestorCheckCode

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

def readFee (m q h : Nat) := locateFee m q h + extractBound (q+1) +
  (ageFee (q+1) + stageFee (q+1) + 12) + 6

theorem read_steps (hh : 0 < h) (k : Nat) (i : Slot q) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) : (read h k i t).steps ≤ readFee m q h := by
  have low := locate_steps h k i len views
  cases yes : (locate h k i t).value with
  | none =>
    simp only [read,yes]
    unfold readFee
    omega
  | some a =>
    have ok := fits len views
    have mem : a.1.1 ∈ (records t.log).leaks :=
      List.mem_iff_getElem?.mpr ⟨_,(locate_found hh yes).2.1⟩
    have paid : (pack (records t.log) t.dag i a).steps ≤ ageFee (q+1) + stageFee (q+1) + 12 :=
      Nat.add_le_add_right (Nat.add_le_add (measureAge_steps ok _ (ok.view _ mem) _)
        (stage_steps ok _ _ _ _)) _
    simp only [read,yes,extract_value]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add low (extract_steps len)) paid)
      (by decide : 2 ≤ 6)

theorem read_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ readFee (m z) (q z) (h z)) :=
  let pn := pq.add (PolyBound.const 1)
  (((locate_poly pm pq ph).add (extract_poly pn)).add
    (((age_poly pn).add (stage_poly pn)).add (PolyBound.const 12))).add (PolyBound.const 6)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.AncestorCheck
