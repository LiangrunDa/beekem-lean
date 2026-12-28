module

public import Proofs.BeeKEM.Security.SelectLevelsSharedProduct

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Couple

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Concentration Registration

variable {Ω X : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : Bool → Ω → X) (R : X → X → Prop)

variable [IsProbabilityMeasure μ] {p : X → Prop}

theorem rate_le (sub : ∀ x y, R x y → p x ∨ p y) (b c : Bool) :
    rate μ v R b c ≤ μ {w | p (v b w)} + μ {w | p (v c w)} := by
  let A b := {w | p (v b w)}
  have le : {w : Ω × Ω | R (v b w.1) (v c w.2)} ⊆
      A b ×ˢ Set.univ ∪ Set.univ ×ˢ A c := by
    intro w hw
    exact (sub _ _ hw).imp (fun h ↦ ⟨h,trivial⟩) (fun h ↦ ⟨trivial,h⟩)
  exact (measure_mono le).trans ((measure_union_le _ _).trans_eq (by simp [A]))

theorem risk_le (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)}) (n : Nat)
    (sub : ∀ x y, R x y → p x ∨ p y) : risk μ v R n ≤ 4 * (both μ v meas n).value p := by
  by_cases zero : n = 0
  · simp [risk,both,pair,active,zero]
  have bothSides := rate_le μ v R sub
  simp only [risk,both,pair,active,ite_eq_right zero]
  apply le_trans (add_le_add (add_le_add (bothSides true true) (bothSides true false))
    (add_le_add (bothSides false true) (bothSides false false)))
  exact le_of_eq (by ring)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Couple
