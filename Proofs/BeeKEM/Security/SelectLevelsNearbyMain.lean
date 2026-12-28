module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyClose

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)
    (sparse : Sparse S) {R : Nat → Nat} (D : EditBudget q R)
include pm pq room ok sparse

section
variable {C : FlexCase P bits m q → References m q}
    {r : FlexCase P bits m q → Threshold R}
    (secure : Paper.Menu.Core S q reveal (fun T ↦ flexNear D (C T) (r T) S T))
include secure

theorem flex_near_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T ((C T).pending (r T) T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T ((C T).pending (r T) T.d)) fun T ↦
    D.flex_near (C T) (r T) T pm pq room sparse ok (Checks.of_core secure T)

include ph small in
theorem flex_near :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T ((C T).pending (r T) T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_near_test pm pq room ok sparse D secure)

end

section
variable {C : RawCase P bits m q → References m q}
    {r : RawCase P bits m q → Threshold R}
    (secure : Paper.Menu.Core S q reveal (fun A ↦ rawNear D (C A) (r A) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (nearRoot D (C A) (r A) S A))
include secure extra

theorem raw_near_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A ((C A).pending (r A) A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A ((C A).pending (r A) A.d)) fun A ↦
    D.raw_near (C A) (r A) A pm pq room sparse ok (Checks.of_core secure A) (extra A)

include ph small in
theorem raw_near :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A ((C A).pending (r A) A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_near_test pm pq room ok sparse D secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
