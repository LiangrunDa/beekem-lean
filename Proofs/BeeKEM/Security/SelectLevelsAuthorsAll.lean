module

public import Proofs.BeeKEM.Security.SelectLevelsAuthorsPlayers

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

theorem flex_authors_test (few : ∀ T, UniformSmall (flexMass hh S T (excess (C T).radius T.d))) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T (overdue T.d)) fun T ↦
    (C T).pay.flex_author_close pm pq room ok sparse T (Checks.of_core secure T) (few T)

include ph small in
theorem flex_authors (few : ∀ T, UniformSmall (flexMass hh S T (excess (C T).radius T.d))) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_authors_test pm pq room ok sparse secure few)

end

theorem flex_bounded_authors (r : Nat) (T : FlexCase P bits m q)
    (tests : Checks S q
      (flexNear (EditBudget.fixed pq (2*r)) (fourRef m q) (.full (fun _ ↦ 2*r+1)) S T))
    (all : flexSupports hh S T (boundedAuthors r T.d)) :
    UniformSmall (flexKI S hh T.player) :=
  ((EditBudget.fixed pq (2*r)).flex_leaf pm pq room ok sparse T tests).mpr
    ((bounded_sub T.d r).flex_small pm pq room sparse T all)

section
variable {C : RawCase P bits m q → MemberBudget q}
    (secure : Paper.Menu.Core S q reveal (fun A ↦
      rawNear (C A).pay (fourRef m q) (.full (C A).radius) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (C A).pay (fourRef m q) (.full (C A).radius) S A))
include secure extra

theorem raw_authors_test (few : ∀ A, UniformSmall (rawMass hh S A (excess (C A).radius A.d))) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A (overdue A.d)) fun A ↦
    (C A).pay.raw_author_close pm pq room ok sparse A (Checks.of_core secure A) (extra A) (few A)

include ph small in
theorem raw_authors (few : ∀ A, UniformSmall (rawMass hh S A (excess (C A).radius A.d))) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_authors_test pm pq room ok sparse secure extra few)

end

theorem raw_bounded_authors (r : Nat) (A : RawCase P bits m q)
    (tests : Checks S q
      (rawNear (EditBudget.fixed pq (2*r)) (fourRef m q) (.full (fun _ ↦ 2*r+1)) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (EditBudget.fixed pq (2*r)) (fourRef m q) (.full (fun _ ↦ 2*r+1)) S A))
    (all : rawSupports hh S A (boundedAuthors r A.d)) :
    UniformSmall (rawKI S hh A.player q) :=
  ((EditBudget.fixed pq (2*r)).raw_leaf pm pq room ok sparse A tests extra).mpr
    ((bounded_sub A.d r).raw_small pm pq room sparse A all)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
