module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalFits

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

noncomputable def ratio (d l u : Nat) : ℝ :=
  (w.denom d l u : ℝ) / w.num d l u

noncomputable def penalty (d u : Nat) : ℝ :=
  if d ≤ u then 0 else 1 / ((w.step : ℝ) * (u+1))

noncomputable def narrow (d l u : Nat) : ℝ :=
  if d ≤ u then 1 else ((u : ℝ)+1) / (↑(u+1-l : Nat) : ℝ)

theorem penalty_bounds (d u : Nat) :
    0 ≤ w.penalty d u ∧ w.penalty d u ≤ 1 := by
  unfold penalty
  split
  · exact ⟨le_rfl,zero_le_one⟩
  have pos : (1 : ℝ) ≤ w.step := by exact_mod_cast w.step_pos
  have le : (1 : ℝ) ≤ w.step * ((u : ℝ)+1) := one_le_mul_of_one_le_of_one_le pos
    (by simp)
  exact ⟨by positivity,div_le_one_of_le₀ le (zero_le_one.trans le)⟩

theorem narrow_bounds (d : Nat) (le : l ≤ u) :
    1 ≤ narrow d l u ∧ narrow d l u ≤ (l : ℝ)+1 := by
  unfold narrow
  split
  · simp
  have pos : (0 : ℝ) < ↑(u+1-l : Nat) := by exact_mod_cast (show 0 < u+1-l by omega)
  rw [le_div_iff₀ pos,div_le_iff₀ pos,one_mul]
  have aux : u+1 ≤ (l+1)*(u+1-l) := by
    have := Nat.le_mul_of_pos_right l (show 0 < u+1-l by omega)
    rw [Nat.succ_mul]
    omega
  exact ⟨by exact_mod_cast (Nat.sub_le (u+1) l),by exact_mod_cast aux⟩

theorem factor (base : w.base = 1) (d : Nat) (le : l ≤ u) :
    w.ratio d l u = w.den l * (w.penalty d u + 1) * narrow d l u := by
  by_cases full : d ≤ u
  · simp [ratio,denom,num,penalty,narrow,full,base]
  have step : (0 : ℝ) < w.step := by exact_mod_cast w.step_pos
  have pos : (0 : ℝ) < ↑(u+1-l : Nat) := by exact_mod_cast (show 0 < u+1-l by omega)
  simp only [ratio,denom,num,penalty,narrow,ite_eq_right full,den,base,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  field_simp

end Weight

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
