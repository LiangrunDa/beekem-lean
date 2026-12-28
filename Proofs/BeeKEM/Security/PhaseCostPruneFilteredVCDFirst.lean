module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDContactPilotFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.First

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open scoped ENNReal

variable {m n q k t s B : Nat} {Ω : Type} [MeasurableSpace Ω]

def sizeAt (q k : Nat) (Y : Fin t → Trace m) : Nat :=
  if (List.finRange t).all (fun i ↦ possible q k (Y i)) then width q k Y else t

theorem size_le (q k : Nat) (Y : Fin t → Trace m) : sizeAt q k Y ≤ t := by
  unfold sizeAt
  split
  · exact (shorter (adjacent q k Y) (List.finRange t)).trans List.length_finRange.le
  exact le_rfl

theorem passes {Y : Fin t → Trace m} (ok : pass q k B Y = true) : sizeAt q k Y ≤ B := by
  obtain ⟨valid,small⟩ := Bool.and_eq_true _ _ |>.mp ok
  rw [sizeAt,ite_eq_left valid]
  exact of_decide_eq_true small

theorem below {Y : Fin t → Trace m} (enough : B < t)
    (le : sizeAt q k Y ≤ B) : pass q k B Y = true := by
  unfold sizeAt at le
  split at le
  · exact (Bool.and_eq_true ..).mpr ⟨‹_›,decide_eq_true le⟩
  exact (not_le_of_gt enough le).elim

theorem subsample {Y : Fin n → Trace m} {Z : Fin t → Trace m}
    (sub : Set.range Z ⊆ Set.range Y) (ok : pass q k B Y = true) :
    pass q k (B+B) Z = true := by
  obtain ⟨clear,thin⟩ := over ok
  exact under ⟨fun x hx ↦ clear _ (sub hx),Ordinary.sparse_sub thin sub⟩

noncomputable abbrev drawsOf (μ : Measure Ω) (t : Nat) := Measure.pi (fun _ : Fin t ↦ μ)

def bad (X : Ω → Trace m) (q k B t : Nat) :=
  {v : Fin t → Ω | pass q k B (X ∘ v) = false}

noncomputable def fail (μ : Measure Ω) (X : Ω → Trace m) (q k B t : Nat) :=
  (drawsOf μ t).real (bad X q k B t)

noncomputable def expected (μ : Measure Ω) (X : Ω → Trace m) (q k t : Nat) :=
  ∫ v : Fin t → Ω, (sizeAt q k (X ∘ v) : ℝ) ∂drawsOf μ t

noncomputable def excess (μ : Measure Ω) (X : Ω → Trace m) (q k B t : Nat) :=
  max (expected μ X q k t - B) 0

theorem nn (μ : Measure Ω) (X : Ω → Trace m) (q k B t : Nat) :
    0 ≤ excess μ X q k B t := le_max_right _ _

variable (μ : Measure Ω) (X : Ω → Trace m) [IsProbabilityMeasure μ]
    [Countable Ω] [MeasurableSingletonClass Ω]

theorem integrable (q k t : Nat) :
    Integrable (fun v : Fin t → Ω ↦ (sizeAt q k (X ∘ v) : ℝ)) (drawsOf μ t) := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable t
  filter_upwards with v
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (size_le _ _ _)

theorem sub_fail (q k B : Nat) (le : t ≤ n) :
    fail μ X q k (B+B) t ≤ fail μ X q k B n := by
  let e : Fin t ↪ Fin n := ⟨Fin.castLE le,Fin.castLE_injective le⟩
  have law := Batch.Pool.read_preserving e μ
  unfold fail
  rw [← law.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  refine measureReal_mono ?_
  intro v bad
  apply Bool.eq_false_iff.mpr
  intro ok
  have sub : Set.range (X ∘ (v ∘ e)) ⊆ Set.range (X ∘ v) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  exact Bool.noConfusion (bad.symm.trans (subsample sub ok))

theorem upper (q k B t : Nat) : excess μ X q k B t ≤ t * fail μ X q k B t := by
  let E := bad X q k B t
  let ν := drawsOf μ t
  have int : Integrable (E.indicator (1 : (Fin t → Ω) → ℝ)) ν :=
    (integrable_const _).indicator (Set.to_countable _).measurableSet
  have le (v : Fin t → Ω) : (sizeAt q k (X ∘ v) : ℝ) ≤ B + t * E.indicator 1 v := by
    by_cases no : v ∈ E
    · rw [Set.indicator_of_mem no,Pi.one_apply,mul_one]
      exact (Nat.cast_le.mpr (size_le _ _ _)).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    rw [Set.indicator_of_notMem no,mul_zero,add_zero]
    exact Nat.cast_le.mpr (passes (Bool.eq_true_of_not_eq_false no))
  have h := integral_mono (integrable μ X q k t)
    ((integrable_const (B : ℝ)).add (int.const_mul t)) le
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const (B : ℝ)) (int.const_mul t),
    integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_indicator_one (Set.to_countable E).measurableSet] at h
  apply max_le
  · exact sub_le_iff_le_add'.mpr h
  exact mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

theorem larger (q k B : Nat) (le : t ≤ n) :
    excess μ X q k (B+B) t ≤ t * fail μ X q k B n :=
  (upper μ X q k _ t).trans
    (mul_le_mul_of_nonneg_left (sub_fail μ X q k B le) (Nat.cast_nonneg _))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.First
