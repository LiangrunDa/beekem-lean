module

public import Proofs.BeeKEM.Security.SelectLevelsReentryDemand

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Reentry

open TracePlan (chosen required roster Ordered)
open Cover (touched)
open LeafChoice (rowCosts blocked)
open SplitRows (positions rowFee column)
open Intervals (support limited pressure pivot)
open RowBox (roof)
open Replay (RealLog)

variable {hh : 0 < h} {i j : Slot q} {k : Nat} {t : Transcript (User m)}

open TracePlan (extra InitialClear ExtraClear)
open SplitRows (separation enough)
open Names (mandatory)

variable {L B r : Nat}

def orders (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Separator.fee (roster i t ∪ extra hh i t).toLeft (blocked k t)

def Eligible (hh : 0 < h) (k L B : Nat) (i : Slot q) (t : Transcript (User m)) :=
  InitialClear k i t ∧ ExtraClear hh k i t ∧ orders hh k i t ≤ L ∧ upper hh k i t ≤ B

def OrderedCase (hh : 0 < h) (k L B : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Ordered i t ∧ InitialClear k i t ∧
    Separator.fee (roster i t).toLeft (blocked k t) ≤ L ∧ upper hh k i t ≤ B

def Small (hh : 0 < h) (k r a b : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Ordered i t ∧ InitialClear k i t ∧ min (roster i t).toLeft.card (blocked k t).card ≤ r ∧
    demand hh k i t ≤ Nat.log 3 (a+1) ∧ (deep hh i t).card ≤ Nat.log h (b+1)

theorem small_roster {a b : Nat} (ok : Small hh k r a b i t) :
    OrderedCase hh k ((m+1)^r) ((a+1)*(b+1)) i t := by
  obtain ⟨order,clear,few,light,short⟩ := ok
  exact ⟨order,clear,(SplitRows.separate_pow clear).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) few),by_logs light short⟩

variable (run : RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem mandatory_eq :
    mandatory hh i t = (roster i t ∪ extra hh i t).toLeft := by
  rw [coordinates run hit.2.2]
  ext x
  rw [Names.mem_mandatory,mem_toLeft,TracePlan.mem_chosen]
  rfl

theorem separation_eq : separation hh k i t = orders hh k i t := by
  rw [separation,mandatory_eq run hit,orders]

theorem ordered_eligible (ok : OrderedCase hh k L B i t) : Eligible hh k L B i t := by
  obtain ⟨order,clear,few,cheap⟩ := ok
  have no := run.ordered_extra hit.2.2 order
  exact ⟨clear,TracePlan.extra_clear_empty no,by simpa only [orders,no,union_empty] using few,cheap⟩

theorem eligible_enough (ok : Eligible hh k L B i t) : enough q h k L B i t := by
  obtain ⟨initial,rest,few,cheap⟩ := ok
  have good := Retention.mandatory hh ((run.full_roster hit).mpr ⟨initial,rest⟩)
  exact (SplitRows.enough_iff good (fee_bounds.2.trans cheap)).mpr
    ((separation_eq run hit).trans_le few)

end Reentry

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
