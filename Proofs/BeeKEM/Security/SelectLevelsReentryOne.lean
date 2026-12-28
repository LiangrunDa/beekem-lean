module

public import Proofs.BeeKEM.Security.SelectLevelsReentryVolume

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

open Exposure (fee)
open Levels.Retention (level want)

theorem limit_zero (hh : 0 < h) (E : Evidence m q h) (M : Profile m q) (j : Slot q) :
    E.limit j M = 0 ↔ E.row j = false := by
  have pos : 0 < E.limit j M ↔ E.row j = true := by
    refine ⟨(E.limit_ok j M).2.1,fun good ↦ ?_⟩
    exact Evidence.le_limit ⟨fun _ ↦ good,fun _ _ _ lt ↦ by omega⟩ hh
  rw [← Bool.not_eq_true,← pos,Nat.not_lt,Nat.le_zero]

theorem fee_zero (hh : 0 < h) (M : Profile m q) :
    j ∈ (fee k i t).toRight ↔
      Sum.inr j ∈ touched i t.log ∧ (Evidence.byLog q h k t).limit j M = 0 := by
  rw [fee,mem_toRight,mem_inter,Exposure.revealed_iff,limit_zero hh]
  rfl

theorem limited_one (M : Profile m q)
    (one : (Intervals.cap h M (positions i t)).val = 1) :
    limited (column h M (positions i t)) (roof (Evidence.byLog q h k t) M)
      (positions i t) = (fee k i t).toRight.map .inr := by
  have pos : 0 < h := by
    have := (Intervals.cap h M (positions i t)).isLt
    omega
  ext a
  rw [limited,mem_filter]
  cases a with
  | inl b => simp [positions]
  | inr j =>
    rw [SplitRows.mem_positions]
    have contains : Sum.inr (α := User m) j ∈ (fee k i t).toRight.map .inr ↔
        j ∈ (fee k i t).toRight := by simp
    rw [contains,fee_zero pos M]
    exact and_congr_right fun _ ↦ by
      change (Evidence.byLog q h k t).limit j M < (Intervals.cap h M (positions i t)).val ↔ _
      rw [one,Nat.lt_one_iff]

theorem pressure_one (M : Profile m q)
    (one : (Intervals.cap h M (positions i t)).val = 1) :
    pressure (column h M (positions i t)) (roof (Evidence.byLog q h k t) M)
      (positions i t) = ((fee k i t).toRight.card : ℝ) := by
  have pos : 0 < h := by
    have := (Intervals.cap h M (positions i t)).isLt
    omega
  rw [pressure,limited_one M one,sum_map]
  calc
    _ = ∑ _j ∈ (fee k i t).toRight, (1 : ℝ) := by
      apply sum_congr rfl
      intro j mem
      change 1 / (((Evidence.byLog q h k t).limit j M : ℝ) + 1) = 1
      simp [((fee_zero pos M).mp mem).2]
    _ = _ := by simp

theorem single_cap (simple : deep hh i t = ∅)
    (live : (rowCosts (Evidence.byLog q h k t) (required hh i t) i t false).Nonempty) :
    (Intervals.cap h (required hh i t) (positions i t)).val = 1 := by
  simp only [Intervals.cap,Intervals.peak,SplitRows.right]
  apply le_antisymm
  · apply le_trans (min_le_left ..)
    apply Finset.sup_le
    intro j mem
    by_contra! high
    have on : j ∈ deep hh i t := mem_filter.mpr ⟨mem,high⟩
    rw [simple] at on
    contradiction
  obtain ⟨j,hj⟩ := live
  obtain ⟨mem,on⟩ := mem_filter.mp hj
  exact le_min (le_trans (show 1 ≤ (required hh i t).keep j from on) (le_sup mem)) hh

theorem shallow_fee (run : RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (order : Ordered i t) (simple : deep hh i t = ∅) :
    rowFee hh k i t = factor (fee k i t).toRight.card (rows i t).card := by
  rw [row_ordered run up order,simple,prod_empty,mul_one]
  by_cases live : (rows i t).Nonempty
  · have one := single_cap (k := k) simple (by
      rw [run.row_costs_zero up,run.ordered_roster up order]
      exact live)
    have eq : load hh k i t = (fee k i t).toRight.card := by
      simp only [load,pressure_one _ one,Nat.floor_natCast]
    rw [eq]
  simp [factor,not_nonempty_iff_eq_empty.mp live]

end Reentry

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
