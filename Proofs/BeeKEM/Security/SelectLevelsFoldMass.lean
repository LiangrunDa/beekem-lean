module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Fold

section Rate

variable {Ω I : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    [Fintype I] (μ : Measure Ω) [IsFiniteMeasure μ]

omit [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] in
theorem indicator (f : Ω → Bool) :
    (fun x ↦ bit (f x)) = {x | f x = true}.indicator (fun _ ↦ (1 : ℝ)) := by
  funext x
  simp [bit,Set.indicator]

theorem integrable_bit (f : Ω → Bool) : Integrable (fun x ↦ bit (f x)) μ := by
  rw [indicator]
  exact (integrable_const _).indicator (Set.to_countable _).measurableSet

omit [IsFiniteMeasure μ] in
theorem integral_bit (f : Ω → Bool) :
    (∫ x, bit (f x) ∂μ) = μ.real {x | f x = true} := by
  rw [indicator f,integral_indicator_const _ (Set.to_countable _).measurableSet,
    smul_eq_mul,mul_one]

theorem mass (f : Ω → Bool) (g : I → Ω → Bool) (take : I → Prop) [DecidablePred take]
    (point : ∀ x, bit (f x) = ∑ i, if take i then bit (g i x) else 0) :
    μ.real {x | f x = true} = ∑ i, if take i then μ.real {x | g i x = true} else 0 := by
  let y (i : I) (x : Ω) := if take i then bit (g i x) else 0
  have fit (i : I) : Integrable (y i) μ := by
    by_cases yes : take i
    · simpa only [y,ite_eq_left yes] using integrable_bit μ (g i)
    simp only [y,ite_eq_right yes]
    exact integrable_zero _ _ _
  rw [← integral_bit μ f,show (fun x ↦ bit (f x)) = (fun x ↦ ∑ i, y i x) from funext point,
    integral_finsetSum _ (fun i _ ↦ fit i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases yes : take i
  · simp only [y,ite_eq_left yes,integral_bit μ (g i)]
  simp only [y,ite_eq_right yes,integral_zero]

end Rate

theorem sum_depth (F : Mask m q) (j : Slot q) (f : Code F h → ℝ) :
    (∑ d : Fin (h+1), ∑ c, if c.profile.keep j = d.val then f c else 0) = ∑ c, f c := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have test (d : Fin (h+1)) : c.profile.keep j = d.val ↔ c.height j = d := Fin.val_inj
  simp only [test,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
