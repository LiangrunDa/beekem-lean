module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSampleBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedSample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Empirical (either measurable_either either_le)
open Concentration (both)

variable {Ω I X : Type} {v : Bool → Ω → X} {p : X → Prop} {k r N : Nat}

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {hit : I → X → Prop} {R : ℝ≥0∞}

def Rare (μ : Measure Ω) (v : Bool → Ω → X) (n : Nat) (p : X → Prop)
    (hit : I → X → Prop) (N : Nat) (R : ℝ≥0∞) :=
  R^N * Empirical.draws μ N (compatible v n p hit N) ≤ Empirical.draws μ N (every v n p N)

theorem rare_of_empty (none : μ (either v n p) = 0) (pos : 0 < N) :
    Rare μ v n p hit N R := by
  have small : Empirical.draws μ N (compatible v n p hit N) = 0 :=
    measure_mono_null subset (by rw [every_mass,none,zero_pow pos.ne'])
  simp [Rare,small]

theorem rare_of_single [Fintype I] (size : Fintype.card I ≤ 2^N)
    (small : ∀ i, 2 * R * μ (either v n (fun t ↦ p t ∧ hit i t)) ≤ μ (either v n p)) :
    Rare μ v n p hit N R := by
  let w := fun i ↦ μ (either v n (fun t ↦ p t ∧ hit i t))
  obtain ⟨a,ha⟩ : ∃ a, (∀ i, w i ≤ a) ∧ 2 * R * a ≤ μ (either v n p) := by
    rcases isEmpty_or_nonempty I with empty|full
    · exact ⟨0,fun i ↦ isEmptyElim i,by simp⟩
    obtain ⟨j,_,hi⟩ := Finset.exists_max_image univ w univ_nonempty
    exact ⟨w j,fun i ↦ hi i (mem_univ i),small j⟩
  unfold Rare
  rw [every_mass]
  refine (mul_le_mul_right union_le _).trans ?_
  have sum : ∑ i, (w i)^N ≤ (2 : ℝ≥0∞)^N * a^N := by
    calc
      _ ≤ ∑ _i : I, a^N := sum_le_sum fun i _ ↦ pow_le_pow_left (ha.1 i) N
      _ = (Fintype.card I : ℝ≥0∞) * a^N := by rw [sum_const,card_univ,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_left (by exact_mod_cast size) _
  refine (mul_le_mul_right sum _).trans ?_
  rw [← mul_assoc,mul_comm (R^N),← mul_pow,← mul_pow]
  exact pow_le_pow_left ha.2 N

theorem Rare.single (ok : Rare μ v n p hit N R) (pos : 0 < N) (i : I) :
    R * μ (either v n (fun t ↦ p t ∧ hit i t)) ≤ μ (either v n p) := by
  unfold Rare at ok
  rw [every_mass] at ok
  by_contra! high
  have lt := ENNReal.pow_lt_pow_left pos.ne' high
  rw [mul_pow] at lt
  exact lt.not_ge ((mul_le_mul_right (one_le i) _).trans ok)

variable (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})

theorem rare_of_weight [Fintype I] (size : Fintype.card I ≤ 2^N)
    (small : ∀ i, 2 * R * (both μ v meas n).value (fun t ↦ p t ∧ hit i t) ≤
      μ (either v n p)) : Rare μ v n p hit N R :=
  rare_of_single size fun i ↦
    (mul_le_mul_right (either_le (μ := μ) meas n _).1 _).trans (small i)

theorem Rare.weight (ok : Rare μ v n p hit N R) (pos : 0 < N) (i : I) :
    R * (both μ v meas n).value (fun t ↦ p t ∧ hit i t) ≤ 2 * μ (either v n p) := by
  refine (mul_le_mul_right (either_le (μ := μ) meas n _).2 R).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (ok.single pos i) _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedSample
