module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod
public import Proofs.BeeKEM.Security.Family

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Atomic

open MeasureTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable X] [MeasurableSingletonClass X]
    [Countable Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]

noncomputable def gap (μ : Measure X) (f : Bool → X → Bool) : ℝ :=
  |μ.real {x | f true x = true} - μ.real {x | f false x = true}|

private theorem section_law (f : X × Y → Bool) :
    Integrable (fun x ↦ ν.real {y | f (x,y) = true}) μ ∧
    (μ.prod ν).real {w | f w = true} = ∫ x, ν.real {y | f (x,y) = true} ∂μ := by
  let E := {w | f w = true}
  have hE := (Set.to_countable E).measurableSet
  have h : Integrable (E.indicator (1 : X × Y → ℝ)) (μ.prod ν) :=
    (integrable_const 1).indicator hE
  have eq : (fun x ↦ ν.real {y | f (x,y) = true}) =
      fun x ↦ ∫ y, E.indicator (1 : X × Y → ℝ) (x,y) ∂ν := by
    funext x
    rw [← integral_indicator_one (Set.to_countable {y | f (x,y) = true}).measurableSet]
    rfl
  rw [eq]
  exact ⟨h.integral_prod_left, (integral_indicator_one hE).symm.trans (integral_prod _ h)⟩

theorem fix (f : Bool → X × Y → Bool) :
    ∃ x, μ {x} ≠ 0 ∧ gap (μ.prod ν) f ≤ gap ν (fun b y ↦ f b (x,y)) := by
  obtain ⟨ht,et⟩ := section_law μ ν (f true)
  obtain ⟨hf,ef⟩ := section_law μ ν (f false)
  have almost : ∀ᵐ x ∂μ, μ {x} ≠ 0 := ae_iff_of_countable.mpr fun _ h ↦ h
  obtain ⟨x,pos,le⟩ := exists_notMem_null_integral_le (ht.sub hf).abs (ae_iff.mp almost)
  refine ⟨x,of_not_not pos,?_⟩
  rw [gap, et, ef, ← integral_sub ht hf]
  exact abs_integral_le_integral_abs.trans le

end Proofs.BeeKEM.Security.Oracle.Atomic
