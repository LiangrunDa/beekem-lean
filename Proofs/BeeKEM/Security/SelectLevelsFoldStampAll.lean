module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampPlayers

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

namespace Threshold

open Varying (height poly_height)
open Registration
open Cuts (Full price)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)
include room ok ph small

section
variable (secure : WithRegistration S q reveal (flex pm pq pl (Spot.always m q) S))
include secure

theorem flex_between_all {p e : Target.Selectors m q → PublicEvent m}
    (part : ∀ d, BetweenEvents q (p d) (rest d L) (e d))
    (few : ∀ T : FlexCase P bits m q, SmallOn bits (flexMass hh S T (e T.d))) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (p T.d)) := by
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  refine (Target.flex_all pm ok.bits pq ph room small).trans ?_
  apply flex_test_close (fun T ↦ flexEvent hh S T (p T.d))
  intro T
  exact close_trans (flex_close pm pq pl room ok T sparse (tests T))
    ((part T.d).flex_active pm pq room sparse T (few T))

theorem flex_spill_all
    (few : ∀ T : FlexCase P bits m q, SmallOn bits (flexMass hh S T (spill T.d L))) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_between_all pm pq pl room ok ph small secure
    (p := overdue) (e := fun d ↦ spill d L) (fun d ↦ between_overdue d L) few

theorem flex_obstruct_all
    (few : ∀ T : FlexCase P bits m q, SmallOn bits (flexMass hh S T (obstruct T.d L))) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (initialHit T.d)) :=
  flex_between_all pm pq pl room ok ph small secure
    (p := initialHit) (e := fun d ↦ obstruct d L) (fun d ↦ between_initial d L) few

end

section
variable (secure : WithRegistration S q reveal (raw pm pq pl (Spot.always m q) S))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (root pm pq pl (Spot.always m q) S A))
include secure out

theorem raw_between_all {p e : Target.Selectors m q → PublicEvent m}
    (part : ∀ d, BetweenEvents q (p d) (rest d L) (e d))
    (few : ∀ A : RawCase P bits m q, SmallOn bits (rawMass hh S A (e A.d))) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (p A.d)) := by
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  refine (Target.raw_all pm ok.bits pq ph room small).trans ?_
  apply raw_test_close (fun A ↦ rawEvent hh S A (p A.d))
  intro A
  exact close_trans (raw_close pm pq pl room ok A sparse (tests A) (out A))
    ((part A.d).raw_active pm pq room sparse A (few A))

theorem raw_spill_all
    (few : ∀ A : RawCase P bits m q, SmallOn bits (rawMass hh S A (spill A.d L))) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_between_all pm pq pl room ok ph small secure out
    (p := overdue) (e := fun d ↦ spill d L) (fun d ↦ between_overdue d L) few

theorem raw_obstruct_all
    (few : ∀ A : RawCase P bits m q, SmallOn bits (rawMass hh S A (obstruct A.d L))) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (initialHit A.d)) :=
  raw_between_all pm pq pl room ok ph small secure out
    (p := initialHit) (e := fun d ↦ obstruct d L) (fun d ↦ between_initial d L) few

end

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
