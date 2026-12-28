module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunShift

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace RunMenu

open Levels.RunBook
open Varying (height poly_height)
open Registration
open Levels.Online.Adaptive.Ordinal (Chart)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open RosterCases (four)

variable (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok ph small

theorem flex_criterion (C : FlexCase P bits m q → Family.Policies.Rules m q)
    (p : FlexCase P bits m q → PublicEvent m)
    (secure : WithRegistration S q reveal
      (fun T ↦ (C T).flex (Spot.always m q) pm pq S T))
    (same : ∀ T, RealIff q ((C T).gap T.d (Family.Policies.Slice.clear T.d)) (p T)) :
    FlexAll hh S m q ↔ ∀ T, four T.d (flexScore hh S T) ∧
      WindowSmall q (flexEvent hh S T (p T)) := by
  obtain ⟨sparse,tests⟩ := Threshold.checked ok.bits secure
  have sep := Family.flex_separate pm pq ph room ok small sparse (hh := hh) p
    (fun T ↦ flex_shift pm pq room ok (C T) sparse T (tests T) (same T))
  refine ⟨fun yes T ↦ ?_,fun yes ↦ sep.mpr fun T ↦ ?_⟩
  · exact ⟨RosterCases.flex_four pm pq room sparse T
      ((Target.flex_all pm ok.bits pq ph room small).mp yes),(sep.mp yes T).2⟩
  exact ⟨RosterCases.flex_overdue pm pq room sparse T (yes T).1,(yes T).2⟩

theorem raw_criterion (C : RawCase P bits m q → Family.Policies.Rules m q)
    (p : RawCase P bits m q → PublicEvent m)
    (secure : WithRegistration S q reveal
      (fun A ↦ (C A).raw (Spot.always m q) pm pq S A))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      ((C A).root (Spot.always m q) pm pq S A))
    (same : ∀ A, RealIff q ((C A).gap A.d (Family.Policies.Slice.clear A.d)) (p A)) :
    RawAll hh S m q ↔ ∀ A, four A.d (rawScore hh S A) ∧
      WindowSmall q (rawEvent hh S A (p A)) := by
  obtain ⟨sparse,tests⟩ := Threshold.checked ok.bits secure
  have sep := Family.raw_separate pm pq ph room ok small sparse (hh := hh) p
    (fun A ↦ raw_shift pm pq room ok (C A) sparse A (tests A) (out A) (same A))
  refine ⟨fun yes A ↦ ?_,fun yes ↦ sep.mpr fun A ↦ ?_⟩
  · exact ⟨RosterCases.raw_four pm pq room sparse A
      ((Target.raw_all pm ok.bits pq ph room small).mp yes),(sep.mp yes A).2⟩
  exact ⟨RosterCases.raw_overdue pm pq room sparse A (yes A).1,(yes A).2⟩

end RunMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
