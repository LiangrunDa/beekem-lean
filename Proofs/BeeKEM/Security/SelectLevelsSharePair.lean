module

public import Proofs.BeeKEM.Security.SelectLevelsShareMass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Registration (active)

variable {Ω X I : Type} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Bool → Ω → X) (p : X → Prop) (f : X → I)

noncomputable def matchRate (b c : Bool) :=
  μ.prod μ {w : Ω × Ω | p (v b w.1) ∧ p (v c w.2) ∧ f (v b w.1) = f (v c w.2)}

variable (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})
include meas

theorem matchRate_eq (b c : Bool) :
    matchRate μ v p f b c = ∑ i, μ {w | p (v b w) ∧ f (v b w) = i} *
      μ {w | p (v c w) ∧ f (v c w) = i} := by
  let A := fun b i ↦ {w | p (v b w) ∧ f (v b w) = i}
  let E := fun i ↦ A b i ×ˢ A c i
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint E := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ h g ↦ ne (h.1.2.symm.trans g.1.2)
  have mA (s i) : MeasurableSet (A s i) := meas s (fun x ↦ p x ∧ f x = i)
  have eq : {w : Ω × Ω | p (v b w.1) ∧ p (v c w.2) ∧ f (v b w.1) = f (v c w.2)} =
      ⋃ i ∈ univ, E i := by
    ext w
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,mem_univ,E,Set.mem_prod,A]
    exact ⟨fun h ↦ ⟨_,trivial,⟨h.1,h.2.2⟩,h.2.1,rfl⟩,fun ⟨_,_,h,g⟩ ↦ ⟨h.1,g.1,h.2.trans g.2.symm⟩⟩
  rw [matchRate,eq,measure_biUnion_finset dis (fun i _ ↦ (mA b i).prod (mA c i))]
  exact sum_congr rfl fun _ _ ↦ Measure.prod_prod _ _

theorem together_eq (n : Nat) :
    (both μ v meas n).together p f =
      active n (matchRate μ v p f true true + matchRate μ v p f false true +
        (matchRate μ v p f true false + matchRate μ v p f false false)) := by
  by_cases zero : n = 0
  · simp [Weights.together,Weights.partMass,both,pair,active,zero]
  simp only [Weights.together,Weights.partMass,both,pair,active,ite_eq_right zero,
    matchRate_eq μ v p f meas,sq,mul_add,add_mul,sum_add_distrib]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration
