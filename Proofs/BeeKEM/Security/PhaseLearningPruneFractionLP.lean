module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFractionGraph

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Fraction

open MeasureTheory
open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord)
open Pack (Feature Labeling)
open Pack.Labeling (Site)
open HeldOut (Trace)
open Joint (limits)

section Atoms

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

theorem atoms (μ : Measure X) [IsProbabilityMeasure μ] (take : X → Prop) [DecidablePred take] :
    (∑ x with take x, μ.real {x}) = μ.real {x | take x} := by
  let s := {x | take x}
  have me : MeasurableSet s := (Set.to_countable _).measurableSet
  have avg := integral_fintype (f := s.indicator (fun _ : X ↦ (1:ℝ)))
    (μ := μ) Integrable.of_finite
  rw [integral_indicator me,setIntegral_const] at avg
  rw [Finset.sum_filter]
  simpa only [smul_eq_mul,mul_one,s,Set.indicator,Set.mem_ofPred_eq,
    mul_ite,mul_zero] using avg.symm

noncomputable def draw (w : X → ℝ) : Measure X :=
  Measure.sum (fun x ↦ ENNReal.ofReal (w x) • Measure.dirac x)

theorem draw_apply (w : X → ℝ) (nn : ∀ x, 0 ≤ w x)
    (take : X → Prop) [DecidablePred take] :
    draw w {x | take x} = ENNReal.ofReal (∑ x with take x, w x) := by
  rw [draw,Measure.sum_apply _ (Set.to_countable _).measurableSet,tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ nn x),Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : take x <;> simp [Measure.dirac_apply,h]

theorem draw_prob (w : X → ℝ) (nn : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1) :
    IsProbabilityMeasure (draw w) := by
  constructor
  simpa [total] using draw_apply w nn (fun _ ↦ True)

end Atoms

variable {m q W B k : Nat} {F : Feature m q W} {pool : Set (Trace m)}

noncomputable local instance patterns (F : Feature m q W) (k : Nat) (pool : Set (Trace m)) :
    Fintype (Pattern F k pool) := Fintype.ofFinite _

def Weights (F : Feature m q W) (k B : Nat) (pool : Set (Trace m)) : Prop :=
  0 < B ∧ ∃ w : Pattern F k pool → ℝ, (∀ p, 0 ≤ w p) ∧
    (∑ p, w p) ≤ B ∧ ∀ i, 1 ≤ ∑ p with p.val i = true, w p

theorem Mass.weights (ok : Mass F k B pool) : Weights F k B pool := by
  obtain ⟨pos,μ,prob,hit⟩ := ok
  refine ⟨pos,fun p ↦ μ.real {p} * B,fun p ↦ mul_nonneg measureReal_nonneg (by positivity),?_,?_⟩
  · have one : (∑ p, μ.real {p}) = 1 := by
      simpa [measureReal_def] using atoms μ (fun _ ↦ True)
    rw [← Finset.sum_mul,one,one_mul]
  intro i
  rw [← Finset.sum_mul,atoms]
  exact (div_le_iff₀ (by positivity : 0 < (B:ℝ))).mp (hit i)

theorem Weights.mass (ok : Weights F k B pool) : Mass F k B pool := by
  classical
  obtain ⟨pos,w,nn,total,hit⟩ := ok
  let empty : Pattern F k pool := ⟨fun _ ↦ false,fun _ _ h ↦ Bool.false_ne_true h |>.elim⟩
  let rest := (B:ℝ) - ∑ p, w p
  let u := fun p ↦ w p + if p = empty then rest else 0
  have ge (p) : w p ≤ u p := by
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr total
    · exact le_rfl
  have hu : (∑ p, u p) = B := by
    unfold u
    rw [Finset.sum_add_distrib,add_comm,Finset.sum_eq_single empty]
    · simp [rest]
    · intro p _ h
      simp [h]
    · simp
  let norm := fun p ↦ u p / (B:ℝ)
  have nonneg (p) : 0 ≤ norm p := div_nonneg ((nn _).trans (ge p)) (by positivity)
  have sum : ∑ p, norm p = 1 := by
    rw [show ∑ p, norm p = (∑ p, u p) / (B:ℝ) from (Finset.sum_div _ _ _).symm,
      hu,div_self (by positivity : (B:ℝ) ≠ 0)]
  refine ⟨pos,draw norm,draw_prob norm nonneg sum,fun i ↦ ?_⟩
  rw [measureReal_def,draw_apply norm nonneg,ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun p _ ↦ nonneg p)]
  unfold norm
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right ((hit i).trans (Finset.sum_le_sum fun p _ ↦ ge p))
    (by positivity)

theorem cover_iff_weights : Cover F k B pool ↔ Weights F k B pool :=
  cover_iff_mass.trans ⟨Mass.weights,Weights.mass⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Fraction
