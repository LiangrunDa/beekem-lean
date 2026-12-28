module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Proofs.BeeKEM.Security.SelectLevelsReentryAll
public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsPlayer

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

def rows (i : Slot q) (t : Transcript (User m)) :=
  (roster i t).toRight.erase i

def deep (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) := Strata.above hh i t 1

theorem volume_eq :
    TracePlan.volume hh i t = ∏ j ∈ deep hh i t, (required hh i t).keep j := by
  unfold TracePlan.volume Lineage.volume
  calc
    _ = ∏ j ∈ deep hh i t, max 1 ((required hh i t).keep j) := by
      symm
      apply prod_filter_of_ne
      intro j _ ne
      exact lt_of_not_ge fun le ↦ ne (max_eq_left le)
    _ = _ := prod_congr rfl fun j mem ↦ max_eq_right (mem_filter.mp mem).2.le

theorem volume_le :
    TracePlan.volume hh i t ≤ h^(deep hh i t).card := by
  rw [volume_eq,← prod_const]
  exact prod_le_prod fun _ _ ↦ TracePlan.required_cap hh i t _

theorem support_count (M : Profile m q) (E : Evidence m q h) :
    (support M (positions i t)).card = (rowCosts E M i t false).card := by
  have eq : support M (positions i t) = (rowCosts E M i t false).map .inr := by
    ext a
    rw [support,mem_filter]
    cases a <;> simp [positions,rowCosts,Retention.level]
  rw [eq,card_map]

theorem rate_eq (x : ℝ) (w : Nat) :
    pivot x w = ⌊x⌋₊ / (w+1) := by
  rw [pivot,← Nat.cast_succ,Nat.floor_div_natCast]

def factor (X w : Nat) := (X/(w+1)+2)^w

noncomputable def load (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  let T := positions i t
  let M := required hh i t
  ⌊pressure (column h M T) (roof (Evidence.byLog q h k t) M) T⌋₊

theorem load_bound : load hh k i t ≤ (Activity.earlier i t).card := by
  unfold load
  refine Nat.floor_le_of_le (Intervals.pressure_le.trans (Nat.cast_le.mpr ?_))
  exact (card_filter_le ..).trans (by rw [positions,card_map]; exact Activity.row_count ..)

theorem factor_mono {X Y : Nat} (le : X ≤ Y) (w : Nat) : factor X w ≤ factor Y w :=
  Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.div_le_div_right le) _) _

variable (run : RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem row_formula :
    rowFee hh k i t =
      factor (load hh k i t) ((chosen (required hh i t)).toRight.erase i).card *
        TracePlan.volume hh i t := by
  unfold rowFee SplitRows.charge Intervals.bill Intervals.choice
  rw [rate_eq,support_count _ (Evidence.byLog q h k t),run.row_costs_zero up,SplitRows.right]
  rfl

theorem row_ordered (order : Ordered i t) :
    rowFee hh k i t = factor (load hh k i t) (rows i t).card *
      ∏ j ∈ deep hh i t, (required hh i t).keep j := by
  rw [row_formula run up,run.ordered_roster up order,volume_eq,rows]

theorem row_bound (order : Ordered i t) :
    rowFee hh k i t ≤ factor (Activity.earlier i t).card (rows i t).card *
      h^(deep hh i t).card := by
  rw [row_formula run up,run.ordered_roster up order]
  exact Nat.mul_le_mul (factor_mono load_bound _) volume_le

end Reentry

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
