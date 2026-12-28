module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveColor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact (amplify)

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set Ω} {r t w B : Nat}

noncomputable def draws (μ : Measure Ω) (t : Nat) := Measure.pi (fun _ : Fin t ↦ μ)

instance : IsProbabilityMeasure (draws μ t) := by unfold draws; infer_instance

noncomputable def slips (s : Set Ω) (x : Fin t → Ω) : Finset (Fin t) := by
  classical
  exact univ.filter fun i ↦ x i ∈ s

omit [MeasurableSpace Ω] in
theorem mem_slips {x : Fin t → Ω} {i : Fin t} : i ∈ slips s x ↔ x i ∈ s := by
  classical
  simp only [slips,mem_filter,mem_univ,true_and]

def passes (s : Set Ω) (t r : Nat) := {x : Fin t → Ω | (slips s x).card ≤ r}

def atIndex (s : Set Ω) (i : Fin t) := {x : Fin t → Ω | x i ∈ s}

theorem measurable_at (ms : MeasurableSet s) (i : Fin t) : MeasurableSet (atIndex s i) :=
  ms.preimage (measurable_pi_apply i)

omit [MeasurableSpace Ω] in
theorem avg (s : Set Ω) (x : Fin t → Ω) :
    ((slips s x).card : ℝ) = ∑ i, (atIndex s i).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  unfold slips
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases hit : x i ∈ s <;> simp [atIndex,Set.indicator,hit]

theorem measurable_count (ms : MeasurableSet s) :
    Measurable (fun x : Fin t → Ω ↦ ((slips s x).card : ℝ)) := by
  simp_rw [avg]
  exact Finset.measurable_fun_sum univ fun i _ ↦ measurable_const.indicator (measurable_at ms i)

theorem measurable_passes (ms : MeasurableSet s) (t r : Nat) : MeasurableSet (passes s t r) := by
  have yes := measurableSet_le (measurable_count (t := t) ms) (measurable_const (a := (r : ℝ)))
  simpa only [passes,Nat.cast_le] using yes

theorem int_count (ms : MeasurableSet s) (t : Nat) :
    Integrable (fun x : Fin t → Ω ↦ ((slips s x).card : ℝ)) (draws μ t) := by
  simp_rw [avg]
  exact integrable_finsetSum _ fun _ _ ↦ (integrable_const _).indicator (measurable_at ms _)

theorem mean (ms : MeasurableSet s) (t : Nat) :
    ∫ x, ((slips s x).card : ℝ) ∂draws μ t = t * μ.real s := by
  simp_rw [avg]
  rw [integral_finsetSum _ (fun _ _ ↦ (integrable_const _).indicator (measurable_at ms _))]
  have prob (i : Fin t) : (draws μ t).real (atIndex s i) = μ.real s :=
    (measurePreserving_eval (fun _ : Fin t ↦ μ) i).measureReal_preimage ms.nullMeasurableSet
  simp only [integral_indicator_const _ (measurable_at ms _),prob,smul_eq_mul,mul_one,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical
