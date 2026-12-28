module

public import Proofs.BeeKEM.Security.SelectLevelsReentryOne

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

open Levels.Retention (level want)
open Exposure (fee)

def held (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  (fee k i t).toRight.card

def width (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  (support (required hh i t) (positions i t)).card

theorem width_le :
    width hh i t ≤ (touched i t.log).toRight.card := by
  apply le_trans (card_filter_le ..)
  rw [positions,card_map]

theorem held_eq (hh : 0 < h) (M : Profile m q) :
    held k i t = ((positions i t).filter fun a ↦
      level (roof (Evidence.byLog q h k t) M) a = 0).card := by
  have eq : (positions i t).filter (fun a ↦ level (roof (Evidence.byLog q h k t) M) a = 0) =
      (fee k i t).toRight.map .inr := by
    ext a
    rw [mem_filter]
    cases a with
    | inl => simp [positions]
    | inr j =>
      rw [SplitRows.mem_positions]
      have contains : Sum.inr (α := User m) j ∈ (fee k i t).toRight.map .inr ↔
          j ∈ (fee k i t).toRight := by simp
      rw [contains,fee_zero hh M]
      rfl
  rw [eq,card_map,held]

theorem twice_pressure (M : Profile m q) (hh : 0 < h) :
    2 * pressure (column h M (positions i t)) (roof (Evidence.byLog q h k t) M)
      (positions i t) ≤ ((touched i t.log).toRight.card : ℝ) + held k i t := by
  let T := positions i t
  let N := roof (Evidence.byLog q h k t) M
  let c := column h M T
  have sub : limited c N T ⊆ T := filter_subset _ _
  have total : T.card = (touched i t.log).toRight.card := card_map _
  rw [← total,held_eq hh M]
  change 2 * (∑ a ∈ limited c N T, (1 : ℝ) / (level N a + 1)) ≤
    (T.card : ℝ) + ((T.filter fun a ↦ level N a = 0).card : ℝ)
  calc
    _ ≤ 2 * ∑ a ∈ T, (1 : ℝ) / (level N a + 1) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)) (by norm_num)
    _ ≤ ∑ a ∈ T, ((1 : ℝ) + if level N a = 0 then 1 else 0) := by
      rw [mul_sum]
      apply sum_le_sum
      intro a _
      split
      · rename_i eq
        norm_num [eq]
      · rename_i ne
        have one : (1 : ℝ) ≤ level N a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        linarith
    _ = _ := by rw [sum_add_distrib,← sum_filter]; simp

theorem load_le : load hh k i t ≤
    ((touched i t.log).toRight.card + held k i t) / 2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [mul_comm]
  have le := twice_pressure (i := i) (k := k) (t := t) (required hh i t) hh
  have small := le_trans (mul_le_mul_of_nonneg_left (Nat.floor_le Intervals.pressure_nonneg)
    (by norm_num)) le
  unfold load
  exact_mod_cast small

end Reentry

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
