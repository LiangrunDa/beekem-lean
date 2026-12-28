module

public import Proofs.BeeKEM.Security.SelectLevelsPinnedAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedSample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Empirical (either measurable_either either_le)
open Concentration (both)

variable {Ω I X : Type} {v : Bool → Ω → X} {p : X → Prop} {k r N : Nat}

def every (v : Bool → Ω → X) (n : Nat) (p : X → Prop) (N : Nat) : Set (Fin N → Ω) :=
  Set.univ.pi (fun _ ↦ either v n p)

def compatible (v : Bool → Ω → X) (n : Nat) (p : X → Prop) (hit : I → X → Prop)
    (N : Nat) : Set (Fin N → Ω) :=
  ⋃ i, every v n (fun x ↦ p x ∧ hit i x) N

variable {hit : I → X → Prop} {x : Fin N → Ω}

theorem every_iff : x ∈ every v n p N ↔ ∀ j, n ≠ 0 ∧ ∃ b, p (v b (x j)) := by
  simp only [every,Set.mem_pi,Set.mem_univ,true_implies,either,Set.mem_ofPred_eq]

theorem compatible_iff : x ∈ compatible v n p hit N ↔
    ∃ i, ∀ j, n ≠ 0 ∧ ∃ b, p (v b (x j)) ∧ hit i (v b (x j)) := by
  simp only [compatible,Set.mem_iUnion,every_iff]

theorem subset : compatible v n p hit N ⊆ every v n p N := by
  intro x yes
  obtain ⟨i,all⟩ := compatible_iff.mp yes
  apply every_iff.mpr
  intro j
  obtain ⟨on,b,good,_⟩ := all j
  exact ⟨on,b,good⟩

theorem contains (i : I) :
    every v n (fun t ↦ p t ∧ hit i t) N ⊆ compatible v n p hit N :=
  Set.subset_iUnion (fun j ↦ every v n (fun t ↦ p t ∧ hit j t) N) i

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem measurable_every (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})
    (n : Nat) (p : X → Prop) (N : Nat) : MeasurableSet (every v n p N) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurable_either meas n p

theorem measurable_compatible [Countable I]
    (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})
    (n : Nat) (p : X → Prop) (hit : I → X → Prop) (N : Nat) :
    MeasurableSet (compatible v n p hit N) :=
  MeasurableSet.iUnion fun _ ↦ measurable_every meas _ _ _

theorem every_mass (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Bool → Ω → X)
    (n : Nat) (p : X → Prop) (N : Nat) :
    Empirical.draws μ N (every v n p N) = (μ (either v n p))^N := by
  simp only [Empirical.draws,every,Measure.pi_pi,prod_const,card_univ,Fintype.card_fin]

theorem one_le (i : I) :
    (μ (either v n (fun t ↦ p t ∧ hit i t)))^N ≤
      Empirical.draws μ N (compatible v n p hit N) := by
  rw [← every_mass]
  exact measure_mono (contains i)

theorem union_le [Fintype I] :
    Empirical.draws μ N (compatible v n p hit N) ≤
      ∑ i, (μ (either v n (fun t ↦ p t ∧ hit i t)))^N := by
  refine (measure_iUnion_fintype_le _ _).trans ?_
  simp only [every_mass,le_refl]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedSample
