module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalFactor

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

namespace Weight

variable (w : Weight) {d l u : Nat}

noncomputable def estimate (d l u : Nat) : ℝ :=
  w.den l * Real.exp (w.penalty d u / 2)

theorem exp_half_le {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    Real.exp (x/2) ≤ x+1 := by
  have lt : x/2 < 1 := by linarith
  refine (Real.exp_bound_div_one_sub_of_interval (by positivity) lt).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr lt)]
  nlinarith

theorem den_lower (l : Nat) : (l : ℝ)+1 ≤ w.den l := by
  have aux := Nat.le_mul_of_pos_left l w.step_pos
  have pos := w.base_pos
  exact_mod_cast (show l+1 ≤ w.den l by unfold den; omega)

theorem estimate_pos (d l u : Nat) : 0 < w.estimate d l u :=
  mul_pos (by exact_mod_cast w.den_pos l) (Real.exp_pos _)

theorem ratio_bounds (base : w.base = 1) (d : Nat) (le : l ≤ u) :
    w.estimate d l u ≤ w.ratio d l u ∧ w.ratio d l u ≤ w.estimate d l u ^ 2 := by
  obtain ⟨lo,hi⟩ := w.penalty_bounds d u
  obtain ⟨left,right⟩ := narrow_bounds d le
  have pos : 0 ≤ (w.den l : ℝ) := by positivity
  rw [w.factor base d le,estimate]
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left (exp_half_le lo hi) pos)
    exact le_mul_of_one_le_right (by positivity) left
  calc
    _ ≤ w.den l * Real.exp (w.penalty d u) * (w.den l : ℝ) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) pos)
        (right.trans (w.den_lower l)) (zero_le_one.trans left) (by positivity)
    _ = _ := by
      rw [mul_pow,sq (Real.exp _),← Real.exp_add,add_halves]
      ring

end Weight

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
