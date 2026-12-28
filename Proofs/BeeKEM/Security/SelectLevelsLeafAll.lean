module

public import Proofs.BeeKEM.Security.SelectLevelsLeafPlayers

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

include pm pq room ok sparse

section
variable {C : FlexCase P bits m q → MemberBudget q}
    (secure : Paper.Menu.Core S q reveal (fun T ↦
      flexNear (C T).pay (fourRef m q) (.full (C T).radius) S T))
include secure

theorem flex_leaf_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (leafGap (C T).radius T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T (leafGap (C T).radius T.d)) fun T ↦
    (C T).pay.flex_leaf_gap_close pm pq room ok sparse T (Checks.of_core secure T)

include ph small in
theorem flex_leaf :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (leafGap (C T).radius T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_leaf_test pm pq room ok sparse secure)

end

theorem flex_bounded_active (r : Nat) (T : FlexCase P bits m q)
    (tests : Checks S q
      (flexNear (EditBudget.fixed pq r) (fourRef m q) (.full (fun _ ↦ r+1)) S T))
    (all : flexSupports hh S T (Rotating (fun _ ↦ r+1) T.d)) :
    UniformSmall (flexKI S hh T.player) :=
  (EditBudget.fixed pq r).flex_rotating pm pq room ok sparse T tests all

theorem flex_bounded_rotations (r : Nat) (T : FlexCase P bits m q)
    (tests : Checks S q
      (flexNear (EditBudget.fixed pq (2*r)) (fourRef m q) (.full (fun _ ↦ 2*r+1)) S T))
    (all : flexSupports hh S T (BoundedRotations r T.d)) :
    UniformSmall (flexKI S hh T.player) := by
  apply (EditBudget.fixed pq (2*r)).flex_rotating pm pq room ok sparse T tests
  exact fun z k pos le b v ↦ BoundedRotations.rotating (all z k pos le b v)

section
variable {C : RawCase P bits m q → MemberBudget q}
    (secure : Paper.Menu.Core S q reveal (fun A ↦
      rawNear (C A).pay (fourRef m q) (.full (C A).radius) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (C A).pay (fourRef m q) (.full (C A).radius) S A))
include secure extra

theorem raw_leaf_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (leafGap (C A).radius A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A (leafGap (C A).radius A.d)) fun A ↦
    (C A).pay.raw_leaf_gap_close pm pq room ok sparse A (Checks.of_core secure A) (extra A)

include ph small in
theorem raw_leaf :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (leafGap (C A).radius A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_leaf_test pm pq room ok sparse secure extra)

end

theorem raw_bounded_active (r : Nat) (A : RawCase P bits m q)
    (tests : Checks S q
      (rawNear (EditBudget.fixed pq r) (fourRef m q) (.full (fun _ ↦ r+1)) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (EditBudget.fixed pq r) (fourRef m q) (.full (fun _ ↦ r+1)) S A))
    (all : rawSupports hh S A (Rotating (fun _ ↦ r+1) A.d)) :
    UniformSmall (rawKI S hh A.player q) :=
  (EditBudget.fixed pq r).raw_rotating pm pq room ok sparse A tests extra all

theorem raw_bounded_rotations (r : Nat) (A : RawCase P bits m q)
    (tests : Checks S q
      (rawNear (EditBudget.fixed pq (2*r)) (fourRef m q) (.full (fun _ ↦ 2*r+1)) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (EditBudget.fixed pq (2*r)) (fourRef m q) (.full (fun _ ↦ 2*r+1)) S A))
    (all : rawSupports hh S A (BoundedRotations r A.d)) :
    UniformSmall (rawKI S hh A.player q) := by
  apply (EditBudget.fixed pq (2*r)).raw_rotating pm pq room ok sparse A tests extra
  exact fun z k pos le b v ↦ BoundedRotations.rotating (all z k pos le b v)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
