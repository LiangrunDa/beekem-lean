module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationIff

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type}

open Registration (active)

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (v : Bool → Ω → X)

noncomputable def pair (n : Nat) (p : X → Prop) :=
  active n (μ {w | p (v true w)} + μ {w | p (v false w)})

theorem pair_mono {p r : X → Prop} (sub : ∀ x, p x → r x) :
    pair μ v n p ≤ pair μ v n r := by
  unfold pair active
  split
  · exact le_rfl
  exact add_le_add (measure_mono fun _ yes ↦ sub _ yes) (measure_mono fun _ yes ↦ sub _ yes)

variable (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})
include meas

theorem split_at (p r : X → Prop) (b : Bool) :
    μ {w | p (v b w)} =
      μ {w | p (v b w) ∧ r (v b w)} + μ {w | p (v b w) ∧ ¬ r (v b w)} := by
  have dis : Disjoint {w | p (v b w) ∧ r (v b w)} {w | p (v b w) ∧ ¬ r (v b w)} :=
    Set.disjoint_left.mpr fun _ yes no ↦ no.2 yes.2
  rw [← measure_union dis (meas b fun x ↦ p x ∧ ¬r x)]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq,Set.mem_union]
  tauto

theorem pair_split (p r : X → Prop) :
    pair μ v n p = pair μ v n (fun x ↦ p x ∧ r x) + pair μ v n (fun x ↦ p x ∧ ¬r x) := by
  unfold pair active
  by_cases zero : n = 0
  · simp [zero]
  simp only [ite_eq_right zero]
  rw [split_at μ v meas p r true,split_at μ v meas p r false]
  ac_rfl

variable [IsProbabilityMeasure μ]

noncomputable def both (n : Nat) : Weights X where
  value := pair μ v n
  empty := by simp [pair,active]
  bound p := by
    unfold pair active
    split
    · exact bot_le
    exact (add_le_add prob_le_one prob_le_one).trans_eq one_add_one_eq_two
  mono := pair_mono μ v
  split := pair_split μ v meas

omit meas [IsProbabilityMeasure μ] in
theorem pair_compare (p : X → Prop) :
    let a := active n (max (μ {w | p (v true w)}) (μ {w | p (v false w)}))
    a ≤ pair μ v n p ∧ pair μ v n p ≤ a + a := by
  unfold pair active
  by_cases zero : n = 0
  · simp [zero]
  simp only [ite_eq_right zero]
  exact ⟨max_le le_self_add le_add_self,add_le_add (le_max_left ..) (le_max_right ..)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration
