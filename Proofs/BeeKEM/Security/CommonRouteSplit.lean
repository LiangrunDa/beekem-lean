module

public import Proofs.BeeKEM.Security.CommonRate
public import Proofs.BeeKEM.Security.CommonWeight

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

section Split

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable Y] [MeasurableSingletonClass Y]
    [Countable Z] [MeasurableSingletonClass Z] [Countable X]

theorem partition (μ : Measure Y) (sel : Y → X) (E : Set Y) :
    μ E = ∑' i, μ {y | sel y = i ∧ y ∈ E} := by
  let B := fun i ↦ {y | sel y = i ∧ y ∈ E}
  have eq : E = ⋃ i, B i := by ext y; simp [B]
  have dis : Pairwise (Function.onFun Disjoint B) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun _ a b ↦ ne (a.1.symm.trans b.1)
  exact (congrArg μ eq).trans (measure_iUnion dis fun i ↦ (Set.to_countable (B i)).measurableSet)

variable {μ : Measure Y} {ν : Measure Z}

theorem route (left : Y → X) (right : Z → X) (on : X → Prop)
    (E : Set Y) (G : Set Z)
    (d : X → Y → Z) (law : ∀ i, on i → MeasurePreserving (d i) μ ν)
    (same : ∀ i, on i → ∀ y, left y = i ↔ right (d i y) = i)
    (active : ∀ y ∈ E, on (left y)) (valid : ∀ z ∈ G, on (right z))
    (sim : ∀ i, on i → ∀ y, left y = i → (y ∈ E ↔ d i y ∈ G)) :
    μ E = ν G := by
  rw [partition μ left, partition ν right]
  apply tsum_congr
  intro i
  by_cases live : on i
  · let T := {z | right z = i ∧ z ∈ G}
    have eq : {y | left y = i ∧ y ∈ E} = d i ⁻¹' T := by
      ext y
      simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, ← same i live y]
      exact and_congr_right (sim i live y)
    rw [eq]
    exact (law i live).measure_preimage (Set.to_countable T).measurableSet.nullMeasurableSet
  · have zero : {y | left y = i ∧ y ∈ E} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy ↦ live (hy.1 ▸ active y hy.2)
    have none : {z | right z = i ∧ z ∈ G} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ live (hz.1 ▸ valid z hz.2)
    rw [zero, none, measure_empty, measure_empty]

theorem adaptive (left : Y → X) (right : Z → X)
    (d : X → Y → Z) (law : ∀ i, MeasurePreserving (d i) μ ν)
    (same : ∀ i y, left y = i ↔ right (d i y) = i) :
    MeasurePreserving (fun y ↦ d (left y) y) μ ν := by
  have meas : Measurable (fun y ↦ d (left y) y) := measurable_of_countable _
  refine ⟨meas, Measure.ext fun G mg ↦ ?_⟩
  rw [Measure.map_apply meas mg]
  refine route left right (fun _ ↦ True) _ _ d (fun i _ ↦ law i)
    (fun i _ ↦ same i) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) ?_
  intro i _ y hy
  rw [Set.mem_preimage, hy]

end Split

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
