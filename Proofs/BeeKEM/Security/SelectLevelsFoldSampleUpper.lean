module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleUse

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Scheme

open scoped Classical

variable {d w N : Nat} (E : Scheme d w)

variable {b : ℝ} {B v : Nat}

theorem success_le (c : E.Code N) (nn : 0 ≤ b)
    (low : ∀ a, (1-E.risk a)^(N-d) ≤ b) :
    (Holdout.samples E.μ (Fin N)).real (E.success c) ≤ b := by
  let H := {j : Fin N // j ∉ E.used c}
  have many : N - d ≤ Fintype.card H := by
    unfold H
    rw [Fintype.card_subtype_compl (fun j : Fin N ↦ j ∈ E.used c),Fintype.card_fin,
      show Fintype.card {j : Fin N // j ∈ E.used c} = (E.used c).card from by simp]
    exact Nat.sub_le_sub_left (E.used_le c) N
  have mp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ E.μ)
    (fun j ↦ j ∈ E.used c)
  have eq := mp.measure_preimage (E.measurable_validate (E.recover c) H).nullMeasurableSet
  have le := E.validate_le (E.recover c) H nn (fun a ↦
    (pow_le_pow_of_le_one (sub_nonneg.mpr (E.risk_le_one a))
      (sub_le_self 1 (E.risk_nonneg a)) many).trans (low a))
  rw [measureReal_def]
  unfold Holdout.samples success
  rw [eq]
  rw [measureReal_def] at le
  unfold Holdout.samples at le
  convert le using 1
  congr 6
  exact Subsingleton.elim _ _

theorem union_le (nn : 0 ≤ b) (low : ∀ a, (1-E.risk a)^(N-d) ≤ b) :
    E.chance N ≤ (Fintype.card (E.Code N) : ℝ) * b := by
  refine (measureReal_mono (E.cover (N := N))).trans ?_
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun c _ ↦ E.success_le c nn low)

open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact (amplify)

theorem upper (count : Fintype.card (E.Code N) ≤ 2^v) (long : B*(v+1) ≤ N-d)
    (high : ∀ a, 1 ≤ B*E.risk a) : E.chance N ≤ 1/2 := by
  have few : (Fintype.card (E.Code N) : ℝ) ≤ (2:ℝ)^v := by exact_mod_cast count
  calc
    _ ≤ (Fintype.card (E.Code N) : ℝ) * (1/(2:ℝ)^(v+1)) := by
      apply E.union_le (by positivity)
      intro a
      exact (pow_le_pow_of_le_one (sub_nonneg.mpr (E.risk_le_one a))
        (sub_le_self 1 (E.risk_nonneg a)) long).trans
        (amplify v (E.risk_nonneg a) (E.risk_le_one a) (high a))
    _ ≤ (2:ℝ)^v * (1/(2:ℝ)^(v+1)) := mul_le_mul_of_nonneg_right few (by positivity)
    _ = 1/2 := by rw [pow_succ]; field_simp

end Scheme

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning
