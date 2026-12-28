module

public import Proofs.BeeKEM.Security.SelectLevelsSharedCover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Couple

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Concentration Registration

variable {Ω X : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : Bool → Ω → X) (R : X → X → Prop)

noncomputable def rate (b c : Bool) :=
  μ.prod μ {w : Ω × Ω | R (v b w.1) (v c w.2)}

noncomputable def risk (n : Nat) :=
  active n (rate μ v R true true + rate μ v R true false +
    (rate μ v R false true + rate μ v R false false))

variable [IsProbabilityMeasure μ]

theorem sections (b : Bool) (s : X → Prop) (a : ℝ≥0∞)
    (low : ∀ x, s x → a ≤ μ {w | R x (v true w)} + μ {w | R x (v false w)}) :
    μ {w | s (v b w)} * a ≤ rate μ v R b true + rate μ v R b false := by
  let E (c : Bool) := {w : Ω × Ω | R (v b w.1) (v c w.2)}
  let H (c : Bool) := toMeasurable (μ.prod μ) (E c)
  let g (c : Bool) (w : Ω) := μ (Prod.mk w ⁻¹' H c)
  have mh (c) : MeasurableSet (H c) := measurableSet_toMeasurable _ _
  have mg (c) : Measurable (g c) := measurable_measure_prodMk_left (mh c)
  have up (w : Ω) (c : Bool) : μ {y | R (v b w) (v c y)} ≤ g c w :=
    measure_mono fun y hy ↦ subset_toMeasurable (μ.prod μ) (E c) (a := (w,y)) hy
  have eq (c) : rate μ v R b c = ∫⁻ w, g c w ∂μ :=
    (measure_toMeasurable (E c) (μ := μ.prod μ)).symm.trans (Measure.prod_apply (mh c))
  rw [eq,eq,← lintegral_add_left (mg true),mul_comm,← setLIntegral_const]
  apply le_trans _ (setLIntegral_le_lintegral {w | s (v b w)} _)
  exact setLIntegral_mono ((mg true).add (mg false))
    fun w hw ↦ (low _ hw).trans (add_le_add (up w _) (up w _))

theorem risk_bound (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)}) (n : Nat) :
    Bound (both μ v meas n) R (risk μ v R n) := by
  intro s a low
  by_cases zero : n = 0
  · simp [risk,both,pair,active,zero]
  simp only [both,pair,active,ite_eq_right zero,risk,add_mul] at low ⊢
  exact add_le_add (sections μ v R true s a low) (sections μ v R false s a low)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Couple
