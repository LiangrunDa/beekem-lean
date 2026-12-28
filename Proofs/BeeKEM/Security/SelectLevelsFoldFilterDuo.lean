module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFilterTransfer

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

namespace RosterCases

open Varying (height poly_height)
open Registration
open RosterTest
open TracePlan (InitialClear Unseen extra)
open Folded.Threshold (overdue_iff)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Folded.Threshold (linear_poly)

variable (few : ∀ z, m z ≤ 1)
variable (ph : PolyBound h) (small : Negligible S.honestError)
include room ok few

section
variable (secure : WithRegistration S q reveal
    (Folded.Threshold.flex pm pq (linear_poly pq) (Spot.always m q) S))
include secure

theorem flex_duo_test : Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
    three T.d (flexScore hh S T) := by
  have sparse := (Threshold.checked ok.bits secure).1
  refine ⟨fun yes T ↦ (flex_four pm pq room sparse T yes).1,fun yes ↦ ?_⟩
  apply (Threshold.flex_duo_test pm pq room ok few secure).mpr
  exact fun T ↦ flex_initial pm pq room sparse T (yes T)

include ph small in
theorem flex_duo_all : FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
    three T.d (flexScore hh S T) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_duo_test pm pq room ok few secure)

end

section
variable (secure : WithRegistration S q reveal
    (Folded.Threshold.raw pm pq (linear_poly pq) (Spot.always m q) S))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (Folded.Threshold.root pm pq (linear_poly pq) (Spot.always m q) S A))
include secure out

theorem raw_duo_test : Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
    three A.d (rawScore hh S A) := by
  have sparse := (Threshold.checked ok.bits secure).1
  refine ⟨fun yes A ↦ (raw_four pm pq room sparse A yes).1,fun yes ↦ ?_⟩
  apply (Threshold.raw_duo_test pm pq room ok few secure out).mpr
  exact fun A ↦ raw_initial pm pq room sparse A (yes A)

include ph small in
theorem raw_duo_all : RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
    three A.d (rawScore hh S A) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_duo_test pm pq room ok few secure out)

end

end RosterCases

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
