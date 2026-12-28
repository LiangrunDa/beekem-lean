module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals.Average

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Function

variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]

theorem normalize {d : Nat} (pos : 0 < d) :
    2 - 1 / (d : ℝ) ≤ Real.exp (3 * Real.log d / 4) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast pos
  have bound := one_div_le_one_div_of_le zero_lt_one hd
  have lo : 0 ≤ 2 - 1 / (d : ℝ) := by norm_num at bound ⊢; linarith
  apply (pow_le_pow_iff_left₀ lo (Real.exp_pos _).le (by decide : (4 : Nat) ≠ 0)).mp
  rw [← Real.exp_natCast_mul,show (↑(4 : Nat)) * (3 * Real.log d / 4) =
    (↑(3 : Nat)) * Real.log d by ring,Real.exp_natCast_mul,Real.exp_log (by positivity)]
  by_cases small : d ≤ 2
  · interval_cases d <;> norm_num
  calc
    _ ≤ (2 : ℝ)^4 := pow_le_pow_left₀ lo (sub_le_self _ (by positivity)) _
    _ ≤ 3^3 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 3 ≤ d)) _

noncomputable def tilt {X : Type} (d : Nat) (S : Finset X) (x : X) [DecidableEq X] : ℝ :=
  (if x ∈ S then Real.log d else 0) - 3 * Real.log d / 4

variable [DecidableEq α] {d : Nat}

theorem tilted_mean (pos : 0 < d) {S : Finset α} (eq : S.card * d = Fintype.card α) :
    ∑ x, Real.exp (tilt d S x) ≤ (Fintype.card α : ℝ) := by
  have mass : ∑ x, Real.exp (if x ∈ S then Real.log d else 0) =
      (Fintype.card α : ℝ) + S.card * ((d : ℝ)-1) := by
    calc
      _ = ∑ x, (1 + if x ∈ S then (d : ℝ) - 1 else 0) := by
        apply sum_congr rfl
        intro x _
        split
        · rw [Real.exp_log (by positivity)]
          ring
        simp
      _ = _ := by simp [sum_add_distrib,mul_sub]
  simp only [tilt,Real.exp_sub,← sum_div,mass]
  rw [div_le_iff₀ (Real.exp_pos _)]
  have eq' : (S.card : ℝ) * d = Fintype.card α := by exact_mod_cast eq
  calc
    _ = (Fintype.card α : ℝ) * (2 - 1 / (d : ℝ)) := by
      rw [← eq']
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (normalize pos) (by positivity)

omit [Fintype α] in
theorem tilted_avg {X : Type} {D : Finset X} (pos : 0 < d) {S : Finset α} (f : X → α)
    (freq : 7 * D.card ≤ 8 * (D.filter fun x ↦ f x ∈ S).card) :
    (D.card : ℝ) * (Real.log d / 8) ≤ ∑ x ∈ D, tilt d S (f x) := by
  have h : 7 * (D.card : ℝ) ≤ 8 * ((D.filter fun x ↦ f x ∈ S).card : ℝ) := by
    exact_mod_cast freq
  have log := Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast pos)
  simp only [tilt,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right h log]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals.Average
