module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFilterDuo
public import Proofs.BeeKEM.Security.SelectLevelsFoldReachAll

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

open Family.Policies.Reach (flexBook rawBook Isolated)

variable (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok ph small

section
variable (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
    (flexBook hh S pq x.1 x.2).flex (Spot.always m q) pm pq S x.1))
include secure

theorem flex_separated :
    ∃ p : FlexCase P bits m q → PublicEvent m,
      (∀ T, Isolated bits T.d (flexMass hh S T) (p T)) ∧
      (∀ T, Residual.Close (totalFlex hh S T.player)
        (fun z k ↦ flexPair hh S T (p T) z (clipped q z k))) ∧
      (FlexAll hh S m q ↔ ∀ T, four T.d (flexScore hh S T) ∧
        WindowSmall q (flexEvent hh S T (p T))) := by
  have sparse := (Threshold.checked ok.bits secure).1
  obtain ⟨p,iso,close,eq⟩ :=
    Family.Policies.Reach.flex_separated pm pq room ok ph small secure
  refine ⟨p,iso,close,fun yes T ↦ ?_,fun yes ↦ eq.mpr fun T ↦ ?_⟩
  · have test := (Target.flex_all pm ok.bits pq ph room small).mp yes
    exact ⟨flex_four pm pq room sparse T test,(eq.mp yes T).2⟩
  exact ⟨flex_overdue pm pq room sparse T (yes T).1,(yes T).2⟩

theorem flex_all (vis : ∀ T : FlexCase P bits m q,
    Family.Policies.Reach.Visible bits T.d (flexMass hh S T)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, four T.d (flexScore hh S T) := by
  have sparse := (Threshold.checked ok.bits secure).1
  refine ⟨fun yes T ↦ flex_four pm pq room sparse T
    ((Target.flex_all pm ok.bits pq ph room small).mp yes),fun yes ↦ ?_⟩
  apply (Family.Policies.Reach.flex_all pm pq room ok ph small secure vis).mpr
  exact fun T ↦ flex_overdue pm pq room sparse T (yes T)

end

section
variable (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
    (rawBook hh S pq x.1 x.2).raw (Spot.always m q) pm pq S x.1))
    (out : ∀ A b, RandomBits.Unary.Root S.S S.T q S.e
      ((rawBook hh S pq A b).root (Spot.always m q) pm pq S A))
include secure out

theorem raw_separated :
    ∃ p : RawCase P bits m q → PublicEvent m,
      (∀ A, Isolated bits A.d (rawMass hh S A) (p A)) ∧
      (∀ A, Residual.Close (totalRaw m q h hh S A.player)
        (fun z k ↦ rawPair hh S A (p A) z (clipped q z k))) ∧
      (RawAll hh S m q ↔ ∀ A, four A.d (rawScore hh S A) ∧
        WindowSmall q (rawEvent hh S A (p A))) := by
  have sparse := (Threshold.checked ok.bits secure).1
  obtain ⟨p,iso,close,eq⟩ :=
    Family.Policies.Reach.raw_separated pm pq room ok ph small secure out
  refine ⟨p,iso,close,fun yes A ↦ ?_,fun yes ↦ eq.mpr fun A ↦ ?_⟩
  · have test := (Target.raw_all pm ok.bits pq ph room small).mp yes
    exact ⟨raw_four pm pq room sparse A test,(eq.mp yes A).2⟩
  exact ⟨raw_overdue pm pq room sparse A (yes A).1,(yes A).2⟩

theorem raw_all (vis : ∀ A : RawCase P bits m q,
    Family.Policies.Reach.Visible bits A.d (rawMass hh S A)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, four A.d (rawScore hh S A) := by
  have sparse := (Threshold.checked ok.bits secure).1
  refine ⟨fun yes A ↦ raw_four pm pq room sparse A
    ((Target.raw_all pm ok.bits pq ph room small).mp yes),fun yes ↦ ?_⟩
  apply (Family.Policies.Reach.raw_all pm pq room ok ph small secure out vis).mpr
  exact fun A ↦ raw_overdue pm pq room sparse A (yes A)

end

end RosterCases

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
