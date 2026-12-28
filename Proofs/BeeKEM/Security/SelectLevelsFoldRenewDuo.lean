module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRenewAll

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
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (few : ∀ z, m z ≤ 1)
variable (ph : PolyBound h) (small : Negligible S.honestError)
include room ok few

section
variable (secure : WithRegistration S q reveal
    (flex pm pq (linear_poly pq) (Spot.always m q) S))
include secure

theorem flex_renew_duo_test : Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
    WindowSmall q (flexEvent hh S T (renewConflict T.d)) := by
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  apply flex_test_close (fun T ↦ flexEvent hh S T (renewConflict T.d))
  intro T
  exact close_trans (flex_close pm pq (linear_poly pq) room ok T sparse (tests T))
    ((renew_duo T.d few).flex_active pm pq room sparse T)

include ph small in
theorem flex_renew_duo_all : FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
    WindowSmall q (flexEvent hh S T (renewConflict T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_renew_duo_test pm pq room ok few secure)

end

section
variable (secure : WithRegistration S q reveal
    (raw pm pq (linear_poly pq) (Spot.always m q) S))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (linear_poly pq) (Spot.always m q) S A))
include secure out

theorem raw_renew_duo_test : Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
    WindowSmall q (rawEvent hh S A (renewConflict A.d)) := by
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  apply raw_test_close (fun A ↦ rawEvent hh S A (renewConflict A.d))
  intro A
  exact close_trans (raw_close pm pq (linear_poly pq) room ok A sparse (tests A) (out A))
    ((renew_duo A.d few).raw_active pm pq room sparse A)

include ph small in
theorem raw_renew_duo_all : RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
    WindowSmall q (rawEvent hh S A (renewConflict A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_renew_duo_test pm pq room ok few secure out)

end

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
