module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEditPlayers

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

namespace EditMenu

open Levels.RunBook.Repair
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

variable (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok ph small

theorem flex_all (B : FlexCase P bits m q → Family.Policies.Rules m q)
    (R : FlexCase P bits m q → Nat)
    (secure : WithRegistration S q reveal
      (fun T ↦ (lift pm pq (B T) (R T)).flex (Spot.always m q) pm pq S T)) :
    FlexAll hh S m q ↔ ∀ T, RosterCases.four T.d (flexScore hh S T) ∧
      WindowSmall q (flexEvent hh S T (far (B T) (R T) T.d)) :=
  RunMenu.flex_criterion pm pq room ok ph small (fun T ↦ lift pm pq (B T) (R T))
    (fun T ↦ far (B T) (R T) T.d) secure (fun T ↦ gap_iff pm pq (B T) (R T) T.d)

theorem raw_all (B : RawCase P bits m q → Family.Policies.Rules m q)
    (R : RawCase P bits m q → Nat)
    (secure : WithRegistration S q reveal
      (fun A ↦ (lift pm pq (B A) (R A)).raw (Spot.always m q) pm pq S A))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      ((lift pm pq (B A) (R A)).root (Spot.always m q) pm pq S A)) :
    RawAll hh S m q ↔ ∀ A, RosterCases.four A.d (rawScore hh S A) ∧
      WindowSmall q (rawEvent hh S A (far (B A) (R A) A.d)) :=
  RunMenu.raw_criterion pm pq room ok ph small (fun A ↦ lift pm pq (B A) (R A))
    (fun A ↦ far (B A) (R A) A.d) secure out (fun A ↦ gap_iff pm pq (B A) (R A) A.d)

end EditMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
