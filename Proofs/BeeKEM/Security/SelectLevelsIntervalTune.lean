module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalUpper

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

noncomputable def pivot (x : ℝ) (s : Nat) := ⌊x / ((s : ℝ)+1)⌋₊

theorem pivot_le {x : ℝ} (pos : 0 ≤ x) {N : Nat} (le : x ≤ N) (s : Nat) :
    pivot x s ≤ N :=
  Nat.floor_le_of_le ((div_le_self pos (by simp : (1 : ℝ) ≤ s + 1)).trans le)

theorem pivot_lt (x : ℝ) (s : Nat) :
    x < ((s : ℝ)+1) * (pivot x s + 1) := by
  rw [mul_comm,← div_lt_iff₀ (show (0 : ℝ) < s + 1 by positivity)]
  exact Nat.lt_floor_add_one _

theorem pivot_base {x : ℝ} (pos : 0 ≤ x) (s : Nat) {b : Nat} (hb : 0 < b) :
    (pivot x s : ℝ) + 2 ≤ ((b : ℝ)+1) * Real.exp (x / ((s : ℝ)+1) / b) := by
  have step : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have low : 0 ≤ x / ((s : ℝ)+1) := by positivity
  have compare := Nat.floor_le low
  have bp : (0 : ℝ) < b := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  rw [mul_add,mul_one,add_mul,mul_div_cancel₀ _ bp.ne',one_mul]
  change (pivot x s : ℝ) ≤ _ at compare
  linarith [div_nonneg low bp.le]

theorem pivot_power {x : ℝ} (pos : 0 ≤ x) (s : Nat) {b : Nat} (hb : 0 < b) :
    ((pivot x s : ℝ)+2)^s ≤ ((b : ℝ)+1)^s * Real.exp (x / b) := by
  refine (pow_le_pow_left₀ (by positivity) (pivot_base pos s hb) s).trans ?_
  rw [mul_pow,← Real.exp_natCast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
