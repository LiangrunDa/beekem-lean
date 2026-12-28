module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDFirst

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

def parcel (Ω : Type) (s t : Nat) :
    (Fin (s*t) → Ω) ≃ (Fin s → Fin t → Ω) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Ω)).trans
    (Equiv.curry (Fin s) (Fin t) Ω)

def many (s t : Nat) (E : Set (Fin t → Ω)) :=
  (parcel Ω s t ⁻¹' Set.univ.pi fun _ : Fin s ↦ Eᶜ)ᶜ

variable (μ : Measure Ω) (X : Ω → Trace m) [IsProbabilityMeasure μ]
    [Countable Ω] [MeasurableSingletonClass Ω]

theorem parcel_law (s t : Nat) :
    MeasurePreserving (parcel Ω s t) (drawsOf μ (s*t)) (drawsOf (drawsOf μ t) s) := by
  let e := parcel Ω s t
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton fun y ↦ ?_⟩
  have undo : e ⁻¹' {y} = {e.symm y} := by
    ext x
    exact e.eq_symm_apply.symm
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),undo]
  simp only [drawsOf,Measure.pi_singleton]
  rw [← (finProdFinEquiv (m := s) (n := t)).prod_comp,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (fun x ↦ μ {x}) (congrFun (congrFun (e.apply_symm_apply y) i) j)

theorem many_rate (E : Set (Fin t → Ω)) (s : Nat) :
    (drawsOf μ (s*t)).real (many s t E) =
      1 - (1-(drawsOf μ t).real E)^s := by
  unfold many
  rw [probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
    (parcel_law μ s t).measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    ← probReal_compl_eq_one_sub (Set.to_countable E).measurableSet]
  simp only [drawsOf,measureReal_def,Measure.pi_pi,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]

theorem many_lower (E : Set (Fin t → Ω)) (s : Nat)
    (large : 1 ≤ s * (drawsOf μ t).real E) :
    1/2 ≤ (drawsOf μ (s*t)).real (many s t E) := by
  have h := Contact.amplify 0 measureReal_nonneg
    ((measureReal_mono (μ := drawsOf μ t) (Set.subset_univ E)).trans_eq probReal_univ) large
  rw [many_rate]
  norm_num at h
  linarith

omit [IsProbabilityMeasure μ] [Countable Ω] [MeasurableSingletonClass Ω] [MeasurableSpace Ω] in
theorem many_size {M : Nat} (b : B+B ≤ M) (enough : B < s*t)
    (v : Fin (s*t) → Ω) (h : v ∈ many s t (bad X q k M t)) :
    B < sizeAt q k (X ∘ v) := by
  by_contra! small
  apply h
  intro i _
  have sub : Set.range (X ∘ parcel Ω s t v i) ⊆ Set.range (X ∘ v) := by
    rintro _ ⟨j,rfl⟩
    exact ⟨finProdFinEquiv (i,j),rfl⟩
  have yes := subsample sub (below enough small)
  have ok := pass_iff.mp yes
  exact fun no ↦ Bool.noConfusion (no.symm.trans (pass_iff.mpr ⟨ok.1,ok.2.trans b⟩))

theorem force (q k : Nat) {M : Nat} (b : B+B ≤ M) (enough : B < s*t) :
    B * (drawsOf μ (s*t)).real (many s t (bad X q k M t)) ≤ expected μ X q k (s*t) := by
  let E := many s t (bad X q k M t)
  have int : Integrable (E.indicator (1 : (Fin (s*t) → Ω) → ℝ)) (drawsOf μ (s*t)) :=
    (integrable_const _).indicator (Set.to_countable _).measurableSet
  have le (v : Fin (s*t) → Ω) : B * E.indicator 1 v ≤ (sizeAt q k (X ∘ v) : ℝ) := by
    by_cases no : v ∈ E
    · rw [Set.indicator_of_mem no,Pi.one_apply,mul_one]
      exact Nat.cast_le.mpr (many_size X b enough v no).le
    rw [Set.indicator_of_notMem no,mul_zero]
    exact Nat.cast_nonneg _
  have h := integral_mono (int.const_mul B) (integrable μ X q k (s*t)) le
  rw [integral_const_mul,integral_indicator_one (Set.to_countable E).measurableSet] at h
  exact h

theorem loss (q k : Nat) {M : Nat} (ps : 0 < s) (b : 4*(B+1) ≤ M) (enough : M ≤ t) :
    fail μ X q k M t ≤ 1/(s:ℝ) + excess μ X q k B (s*t) := by
  have pos : 0 < (s:ℝ) := by exact_mod_cast ps
  by_cases little : fail μ X q k M t ≤ 1/(s:ℝ)
  · exact little.trans (le_add_of_nonneg_right (nn ..))
  have rate : 1 ≤ (s:ℝ) * fail μ X q k M t :=
    (div_le_iff₀' pos).mp (le_of_not_ge little)
  have lower := many_lower μ (bad X q k M t) s rate
  have up : t ≤ s*t := Nat.le_mul_of_pos_left t ps
  have paid := force μ X q k (B := 2*(B+1)) (M := M) (s := s) (t := t)
    (by omega) (by omega)
  have got := (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (2*(B+1)))).trans paid
  push_cast at got
  have one : 1 ≤ expected μ X q k (s*t) - (B:ℝ) := by linarith
  have cap : fail μ X q k M t ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact cap.trans (le_add_of_nonneg_of_le (by positivity) (one.trans (le_max_left _ _)))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.First
