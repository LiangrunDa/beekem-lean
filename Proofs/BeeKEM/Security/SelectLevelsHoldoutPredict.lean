module

public import Proofs.BeeKEM.Security.SelectLevelsHoldoutTrain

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

def predict (v : Bool → Ω → X) (n : Nat) (p : X → Prop) (hit : I → X → Prop)
    (decode : Finset I → I) (b : J → Bool) (H : Type) : Set ((J → Ω) × (H → Ω)) :=
  ⋃ A, train v n p hit b A ×ˢ allSeen v n (fun x ↦ p x ∧ hit (decode A) x) H

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})

noncomputable def samples (μ : Measure Ω) (J : Type) [Fintype J] :=
  Measure.pi (fun _ : J ↦ μ)

instance : IsProbabilityMeasure (samples μ J) := by unfold samples; infer_instance

include meas in
theorem meas_predict (n : Nat) (p : X → Prop) (hit : I → X → Prop) (decode : Finset I → I)
    (b : J → Bool) (H : Type) [Fintype H] : MeasurableSet (predict v n p hit decode b H) :=
  MeasurableSet.iUnion fun A ↦ (meas_train meas n p hit b A).prod (meas_all meas _ _ _)

theorem all_mass (p : X → Prop) :
    samples μ J (allSeen v n p J) = μ (either v n p) ^ Fintype.card J := by
  simp only [samples,allSeen,Measure.pi_pi,prod_const,card_univ]

include meas in
theorem sum_train (n : Nat) (p : X → Prop) (hit : I → X → Prop) (b : J → Bool) :
    (∑ A, samples μ J (train v n p hit b A)) = μ (either v n p) ^ Fintype.card J := by
  rw [← tsum_fintype (L := .unconditional _),← measure_iUnion (disjoint v n p hit b) (meas_train meas n p hit b),
    partition,all_mass]

include meas in
theorem chance {c : ℝ≥0∞} (low : ∀ i, c * μ (either v n (fun x ↦ p x ∧ hit i x)) ≤
    μ (either v n p)) (decode : Finset I → I) (b : J → Bool) (H : Type) [Fintype H] :
    c ^ Fintype.card H * ((samples μ J).prod (samples μ H)) (predict v n p hit decode b H) ≤
      μ (either v n p) ^ (Fintype.card J + Fintype.card H) := by
  unfold predict
  refine (mul_le_mul_right (measure_iUnion_fintype_le _ _) _).trans ?_
  rw [mul_sum,pow_add,← sum_train (μ := μ) meas n p hit b,sum_mul]
  refine sum_le_sum fun A _ ↦ ?_
  rw [Measure.prod_prod,all_mass,mul_left_comm,← mul_pow]
  exact mul_le_mul_right (pow_le_pow_left (low (decode A)) _) _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout
