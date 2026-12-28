module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSerial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Policy

open Neighborhood (value)

variable (C : Policy m q) (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))

def errors :=
  ((need hh i t).filter fun c ↦ value (C.atLog t) c = false) ∪
  ((avoid k i t).filter fun c ↦ value (C.atLog t) c = true)

def misses := (C.errors hh k i t).card

def cost := (Cuts.total hh k i t).choose (C.misses hh k i t)

theorem errors_iff {c : Coord m q} :
    c ∈ C.errors hh k i t ↔
      (c ∈ need hh i t ∧ value (C.atLog t) c = false) ∨
      (c ∈ avoid k i t ∧ value (C.atLog t) c = true) := by
  simp only [errors,mem_union,mem_filter]

theorem misses_zero :
    C.misses hh k i t = 0 ↔
      (∀ c ∈ need hh i t, value (C.atLog t) c = true) ∧
      (∀ c ∈ avoid k i t, value (C.atLog t) c = false) := by
  rw [misses,card_eq_zero,eq_empty_iff_forall_notMem]
  simp only [errors_iff,not_or,not_and,Bool.not_eq_false,Bool.not_eq_true,forall_and]

variable {C} (r : Reader C)

theorem invert_eq : (separate r).invert hh k i t = (C.errors hh k i t).image (serial m q) := by
  simp only [Encoder.invert,changeSet,label_sep,errors,image_union]

theorem error_count : ((separate r).invert hh k i t).card = C.misses hh k i t := by
  rw [invert_eq,card_image_of_injective _ (serial m q).injective]
  rfl

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) (ok : Cuts.Full hh k i t)
include run hit ok

theorem serial_count : ((separate r).used hh k i t).card = Cuts.total hh k i t := by
  rw [Encoder.used,card_image_of_injective _ (injective r t),
    card_union_of_disjoint ((full_iff run hit).mp ok),need,avoid,card_disjSum,
    card_disjSum,Cuts.total]
  omega

theorem serial_cost : (separate r).cost hh k i t = C.cost hh k i t := by
  have clear := (sep_consistent r run hit).mpr ok
  rw [Encoder.cost,Separator.fee,← (separate r).used_card hh k i t clear,serial_count hh k i t r run hit ok,
    error_count]
  rfl

theorem serial_saved : ((separate r).keep hh k i t).card =
    Cuts.total hh k i t - C.misses hh k i t := by
  have clear := (sep_consistent r run hit).mpr ok
  rw [← serial_count hh k i t r run hit ok,(separate r).used_card hh k i t clear,
    error_count,Nat.add_sub_cancel_left]

theorem serial_small {L u : Nat} :
    (separate r).Small hh k i t u L ↔
      min (C.misses hh k i t) (Cuts.total hh k i t - C.misses hh k i t) ≤ u ∨
      Cuts.Size.weight (C.misses hh k i t) (Cuts.total hh k i t - C.misses hh k i t) ≤ Nat.log 2 L := by
  rw [Encoder.Small,and_iff_right ((sep_consistent r run hit).mpr ok),
    Encoder.size,Encoder.weight,error_count,serial_saved hh k i t r run hit ok]

end Policy

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
