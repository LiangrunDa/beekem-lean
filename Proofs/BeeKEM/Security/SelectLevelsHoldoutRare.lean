module

public import Proofs.BeeKEM.Security.SelectLevelsHoldoutUnion

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open TracePlan (Contains)
open Evidence (Stronger gather)
open Interleave (advice encode_eq)

variable {Ω I X : Type} {v : Bool → Ω → X} {p : X → Prop} {k r N L : Nat}

open Empirical (either measurable_either)
variable {J H : Type} [Fintype J] [Fintype H] [Fintype I]
    {hit : I → X → Prop} {decode : Finset I → I}

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ℝ≥0∞} (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})

open SharedSample (compatible compatible_iff every_mass Rare)

variable {e z a b : Nat} {R : ℝ≥0∞}

theorem amplify (one : 1 ≤ R) (bound : N ≤ e*(N-L)) :
    4^N * R^N ≤ ((4*R)^e)^(N-L) := by
  rw [← mul_pow,← pow_mul]
  exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by norm_num) one) bound

include meas in
theorem rare (comp : Compresses hit decode L) (pos : 0 < N) (room : N ≤ e*(N-L))
    (one : 1 ≤ R) (low : ∀ i, (4*R)^e * μ (either v n (fun x ↦ p x ∧ hit i x)) ≤
      μ (either v n p)) :
    Rare μ v n p hit N R := by
  have le : L ≤ N := by
    by_contra! lt
    rw [Nat.sub_eq_zero_of_le lt.le,mul_zero] at room
    exact pos.not_ge room
  unfold Rare
  rw [every_mass]
  apply (ENNReal.mul_le_mul_iff_right
    (pow_ne_zero N (by norm_num : (4 : ℝ≥0∞) ≠ 0))
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).mp
  rw [← mul_assoc]
  exact (mul_le_mul_left (amplify one room) _).trans (union_bound meas comp pos le low)

theorem power_bound (large : 2 ≤ z) (e b : Nat) :
    2 * (4 * (z : ℝ≥0∞)^b)^e ≤ 4 * (z : ℝ≥0∞)^((b+2)*e) := by
  have le : (2 : ℝ≥0∞) ≤ z := by exact_mod_cast large
  rw [pow_mul,pow_add,mul_comm ((z : ℝ≥0∞)^b)]
  apply mul_le_mul' (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  apply pow_le_pow_left
  apply mul_le_mul_left
  exact (show (4 : ℝ≥0∞) = 2^2 by norm_num).le.trans (pow_le_pow_left le _)

open Concentration (both)
open Empirical (either_le)
open SharedSample (Relative Separated)

theorem separated (comp : Compresses hit decode L) (pos : 0 < N) (room : N ≤ e*(N-L))
    (yes : Relative (both μ v meas n) p hit z a ((b+2)*e)) :
    Separated μ v n p hit N z a b := by
  obtain ⟨lo,hi⟩ := either_le (μ := μ) meas n p
  rcases yes with empty|⟨large,good,small⟩
  · have none := nonpos_iff_eq_zero.mp (lo.trans_eq empty)
    exact ⟨SharedSample.rare_of_empty none pos,.inl none⟩
  constructor
  · apply rare meas comp pos room (one_le_pow₀ (by exact_mod_cast (show 1 ≤ z by omega)))
    intro i
    apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top).mp
    rw [← mul_assoc]
    have l := (either_le (μ := μ) meas n (fun x ↦ p x ∧ hit i x)).1
    exact (mul_le_mul' (power_bound large e b) l).trans ((small i).trans hi)
  right
  refine ⟨large,good.trans ?_⟩
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul_right hi _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout
