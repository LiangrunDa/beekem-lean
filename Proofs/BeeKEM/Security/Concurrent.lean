module

public import Proofs.BeeKEM.Security.LiveTrace
public import Proofs.BeeKEM.Security.PositionFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

section Finite

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n q : Nat}
  (D : Data U Ω P n) {A : Game.Player U (Controller.Reply n (Reply U P))}
  [MeasurableSpace Ω] (μ : Measure Ω)

theorem Data.identity [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ]
    (queries : Game.QueryBound A q) (k : Nat) :
    let p := Position.prob μ (uniform n) (D.controller.tree A k) (Game.Accept k true) q
    D.controller.source.game.ki (law μ (uniform n)) A k = (q : ℝ) * |p true - p false| :=
  D.numbered.identity μ queries k

theorem Data.joint_failure (k : Nat) (b : Bool)
    (queries : Game.QueryBound A q) {ε : ℝ≥0∞}
    (calls : ∀ j < q * (2*q + 1), law μ (uniform n)
      {ω | (D.controller.final A k (fun _ ↦ b) ω).ErrorAt j} ≤ ε) :
    law μ (uniform n) {ω | ¬ (D.controller.final A k (fun _ ↦ b) ω).Correct ∨
      (D.controller.source.game.run A k (fun _ ↦ b) ω).autoWin = true} ≤
      ((q * (2*q + 1) : Nat) : ℝ≥0∞) * ε := by
  let N := q * (2*q + 1)
  let bad := fun j ↦ {ω | (D.controller.final A k (fun _ ↦ b) ω).ErrorAt j}
  calc
    _ ≤ law μ (uniform n) (⋃ j ∈ Finset.range N, bad j) := by
      apply measure_mono
      intro ω fail
      obtain ⟨j, hj, err⟩ := D.locate k ω (fun _ ↦ b) A fail
      have recd := D.publishes.recorded A k (fun _ ↦ b) ω
      have len := Sample.calls_le (queries.within recd.1 recd.2)
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (hj.trans_le len), err⟩
    _ ≤ ∑ j ∈ Finset.range N, law μ (uniform n) (bad j) := measure_biUnion_finset_le _ bad
    _ ≤ ∑ _ ∈ Finset.range N, ε := Finset.sum_le_sum fun j hj ↦ calls j (Finset.mem_range.mp hj)
    _ = _ := by simp [N, nsmul_eq_mul]

end Finite

abbrev Players (U : Type) (P : Nat → Suite) (bits : Nat → Nat) :=
  Family.Players U (fun z ↦ Controller.Reply (bits z) (Reply U (P z)))

namespace Concurrent

variable {U : Type} [DecidableEq U] {Ω : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
    [∀ z, MeasurableSpace (Ω z)] (D : ∀ z, Data U (Ω z) (P z) (bits z))
    (μ : ∀ z, Measure (Ω z)) [∀ z, IsProbabilityMeasure (μ z)]

def protocol : PlanB.Protocol U Ω (fun z ↦ State U (Ω z) (P z))
    (fun z ↦ Reply U (P z)) P bits where
  controller z := (D z).controller
  law := μ
  prob _ := inferInstance

variable [∀ z, Countable (Ω z)] [∀ z, MeasurableSingletonClass (Ω z)]
    {A : Players U P bits} {q : Nat → Nat} {ε : Nat → ℝ≥0∞}

theorem positions_iff (queries : ∀ z, Game.QueryBound (A z) (q z)) (poly : PolyBound q) :
    (protocol D μ).experiment.Indistinguishable A ↔
      UniformSmall ((protocol D μ).positions A q) :=
  PlanB.Protocol.positions_iff (D := protocol D μ) (fun z ↦ (D z).numbered) queries poly

theorem correct (queries : ∀ z, Game.QueryBound (A z) (q z)) (poly : PolyBound q)
    (calls : (protocol D μ).CallErrors A q ε) (small : Negligible ε) :
    ((protocol D μ).runs A).Correct (protocol D μ).experiment.law :=
  PlanB.Protocol.correct (D := protocol D μ) (fun z ↦ (D z).publishes) poly queries calls small

theorem of_positions {efficient : Players U P bits → Prop}
    (tests : ∀ A, efficient A → ∃ q ε, (∀ z, Game.QueryBound (A z) (q z)) ∧
      PolyBound q ∧ UniformSmall ((protocol D μ).positions A q) ∧
      (protocol D μ).CallErrors A q ε ∧ Negligible ε) :
    (protocol D μ).experiment.Secure efficient ∧
      ∀ A, efficient A → ((protocol D μ).runs A).Correct (protocol D μ).experiment.law := by
  constructor
  · intro A ha
    obtain ⟨_, _, bound, poly, sec, _⟩ := tests A ha
    exact (positions_iff D μ bound poly).mpr sec
  · intro A ha
    obtain ⟨_, _, bound, poly, _, calls, small⟩ := tests A ha
    exact correct D μ bound poly calls small

end Concurrent
end Proofs.BeeKEM.Security.Live
