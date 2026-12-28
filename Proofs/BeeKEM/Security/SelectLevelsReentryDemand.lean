module

public import Proofs.BeeKEM.Security.SelectLevelsReentryBounds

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

def demand (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  max (width hh i t) (base hh k i t)

theorem held_bound : held k i t ≤ (touched i t.log).toRight.card :=
  card_le_card fun _ mem ↦ mem_toRight.mpr (mem_inter.mp (mem_toRight.mp mem)).1

theorem demand_le : demand hh k i t ≤ (Activity.earlier i t).card := by
  apply le_trans _ (Activity.row_count ..)
  have heldSmall := held_bound (k := k) (i := i) (t := t)
  refine max_le width_le ?_
  unfold base
  split <;> omega

theorem factor_three {x w a : Nat} (hx : x ≤ a) (hw : w ≤ a) :
    factor x w ≤ 3^a := by
  have le := SplitRows.triple (x := (x : ℝ)) (by positivity) (Nat.cast_le.mpr hx) hw
  rwa [rate_eq,Nat.floor_natCast] at le

theorem lower_pow :
    2 ^ (width hh i t + (deep hh i t).card) ≤ rowFee hh k i t := by
  rw [pow_add]
  apply le_trans _ fee_bounds.1
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left ..) _)

theorem upper_pow :
    upper hh k i t ≤ 3 ^ demand hh k i t * h ^ (deep hh i t).card :=
  Nat.mul_le_mul_right _ (factor_three (le_max_right ..) (le_max_left ..))

theorem upper_history :
    upper hh k i t ≤ 3 ^ (Activity.earlier i t).card * h ^ (deep hh i t).card :=
  upper_pow.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) demand_le))

theorem deep_le_width : (deep hh i t).card ≤ width hh i t := by
  rw [width,support_count _ (Evidence.byLog q h 0 t)]
  apply card_le_card
  intro j mem
  obtain ⟨touch,lt⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨touch,(show 0 < (required hh i t).keep j from Nat.zero_lt_of_lt lt)⟩

theorem width_ordered (run : RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (order : Ordered i t) : width hh i t = (rows i t).card := by
  rw [width,support_count _ (Evidence.byLog q h k t),run.row_costs_zero up,
    run.ordered_roster up order,rows]

theorem demand_shallow (simple : deep hh i t = ∅) :
    demand hh k i t = max (width hh i t) (held k i t) := by
  rw [demand,base,ite_eq_left simple]

theorem by_logs {a b : Nat}
    (light : demand hh k i t ≤ Nat.log 3 (a+1))
    (short : (deep hh i t).card ≤ Nat.log h (b+1)) :
    upper hh k i t ≤ (a+1)*(b+1) :=
  upper_pow.trans (Nat.mul_le_mul
    ((Nat.pow_le_pow_right (by decide) light).trans (Nat.pow_log_le_self _ (Nat.succ_ne_zero _)))
    ((Nat.pow_le_pow_right hh short).trans (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))))

end Reentry

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
