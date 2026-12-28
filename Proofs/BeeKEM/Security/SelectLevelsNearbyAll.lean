module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyEarly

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
    (sparse : Sparse S)

structure RangeChoice (q : Nat → Nat) where
  radius : Nat → Nat
  budget : EditBudget q radius

include pm pq room ok sparse

section
variable {choice : FlexCase P bits m q → RangeChoice q}
    (secure : Paper.Menu.Core S q reveal (fun T ↦
      flexNear (choice T).budget (zeroRef m q) (.full _) S T))
include secure

theorem flex_history_test (few : ∀ T, UniformSmall (flexLong S T (choice T).radius)) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (denied T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T (denied T.d)) fun T ↦
    (choice T).budget.flex_history_close pm pq room ok sparse T
      (Checks.of_core secure T) (few T)

include ph small

theorem flex_history (few : ∀ T, UniformSmall (flexLong S T (choice T).radius)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (denied T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_history_test pm pq room ok sparse secure few)

theorem flex_origin :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T
        ((zeroRef m q).pending (.full (choice T).radius) T.d)) := by
  refine (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_test_close _ (fun T ↦ ?_))
  exact (choice T).budget.flex_near (zeroRef m q) (.full _) T pm pq room sparse ok
    (Checks.of_core secure T)

end

section
variable {choice : RawCase P bits m q → RangeChoice q}
    (secure : Paper.Menu.Core S q reveal (fun A ↦
      rawNear (choice A).budget (zeroRef m q) (.full _) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (choice A).budget (zeroRef m q) (.full _) S A))
include secure extra

theorem raw_history_test (few : ∀ A, UniformSmall (rawLong S A (choice A).radius)) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (denied A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A (denied A.d)) fun A ↦
    (choice A).budget.raw_history_close pm pq room ok sparse A
      (Checks.of_core secure A) (extra A) (few A)

include ph small

theorem raw_history (few : ∀ A, UniformSmall (rawLong S A (choice A).radius)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (denied A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_history_test pm pq room ok sparse secure extra few)

theorem raw_origin :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A
        ((zeroRef m q).pending (.full (choice A).radius) A.d)) := by
  refine (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_test_close _ (fun A ↦ ?_))
  exact (choice A).budget.raw_near (zeroRef m q) (.full _) A pm pq room sparse ok
    (Checks.of_core secure A) (extra A)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
