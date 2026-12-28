module

public import Proofs.BeeKEM.Security.PhaseLearningLeaveOne
public import Proofs.BeeKEM.Security.PhaseLearningSource

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Lottery.AddressSampler (finite)

variable {α Ω : Type} {w t D : Nat} {good : Set α} {serve : (Fin t → α) → α → Prop}

def Limit (good : Set α) (serve : (Fin t → α) → α → Prop) (D : Nat) : Prop :=
  ∀ (x : Fin (t+1) → α) (s : Finset (Fin (t+1))),
    (∀ i ∈ s, x i ∈ good ∧ ¬serve (omitAt i x) (x i)) → s.card ≤ D

theorem Limit.sum (ok : Limit good serve D) (x : Fin (t+1) → α) :
    ∑ i, ({a | a ∈ good ∧ ¬serve (omitAt i x) a} : Set α).indicator
      (fun _ ↦ (1 : ℝ)) (x i) ≤ D := by
  classical
  let s := Finset.univ.filter fun i ↦ x i ∈ good ∧ ¬serve (omitAt i x) (x i)
  have le := ok x s (fun _ h ↦ (Finset.mem_filter.mp h).2)
  simp only [Set.indicator,Set.mem_ofPred_eq,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one]
  exact_mod_cast le

theorem finite_real (E : Set (Fin w)) :
    (finite (Fin w)).real E = mean (fun i ↦ E.indicator (fun _ ↦ (1 : ℝ)) i) := by
  classical
  simp only [mean, Set.indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
    measureReal_def,finite,Measure.uniformOfFinset_apply,Finset.card_univ,Fintype.card_fin,
    ENNReal.toReal_div,ENNReal.toReal_natCast]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → α} {Y : Fin w → α}

def Matched (μ : Measure Ω) (X : Ω → α) (Y : Fin w → α) : Prop :=
  ∀ E : Set α, μ.real (X ⁻¹' E) = (finite (Fin w)).real (Y ⁻¹' E)

omit [IsFiniteMeasure μ] in
theorem Limit.held_out (ok : Limit good serve D) (pos : 0 < w)
    (law : Matched μ X Y) :
    mean (fun s : Fin (w^t) ↦ μ.real {ω | X ω ∈ good ∧ ¬serve (list Y s) (X ω)}) ≤
      D / ((t+1 : Nat) : ℝ) := by
  let miss := fun y : Fin t → α ↦ {a | a ∈ good ∧ ¬serve y a}
  let f := fun z : Fin t → Fin w ↦ fun i ↦
    (miss (Y ∘ z)).indicator (fun _ ↦ (1 : ℝ)) (Y i)
  have eq (s : Fin (w^t)) : μ.real {ω | X ω ∈ good ∧ ¬serve (list Y s) (X ω)} =
      mean (f (finFunctionFinEquiv.symm s)) := by
    change μ.real (X ⁻¹' miss (list Y s)) = _
    rw [law,finite_real]
    rfl
  simp_rw [eq]
  exact leave_one pos f D fun z ↦ ok.sum (Y ∘ z)

theorem Limit.bound (ok : Limit good serve D) (pos : 0 < w)
    (law : Matched μ X Y) {goal : Set α} (T : Fin (w^t) → Set Ω)
    (outside : ∀ s ω, ω ∈ T s → X ω ∈ goal ∧ ¬serve (list Y s) (X ω)) :
    mean (fun s ↦ μ.real (T s)) ≤
      μ.real (X ⁻¹' (goal \ good)) + D / ((t+1 : Nat) : ℝ) := by
  let bad := X ⁻¹' (goal \ good)
  let omitted := fun s : Fin (w^t) ↦ {ω | X ω ∈ good ∧ ¬serve (list Y s) (X ω)}
  have le (s) : μ.real (T s) ≤ μ.real bad + μ.real (omitted s) := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le bad (omitted s))
    intro ω mem
    obtain ⟨yes,lack⟩ := outside s ω mem
    by_cases h : X ω ∈ good
    · exact Or.inr ⟨h,lack⟩
    · exact Or.inl ⟨yes,h⟩
  refine (Common.Sample.mean_le le).trans ?_
  rw [Common.Sample.mean_add,mean_const (Nat.pow_pos pos)]
  exact add_le_add le_rfl (ok.held_out pos law)

end Proofs.BeeKEM.Security.Live.Phase.Learning
