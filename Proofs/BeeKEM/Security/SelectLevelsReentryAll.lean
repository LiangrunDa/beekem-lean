module

public import Proofs.BeeKEM.Security.SelectLevelsReentryPlayers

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

theorem flex_roster_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (rosterGap (C T).radius T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T (rosterGap (C T).radius T.d)) fun T ↦
    (C T).pay.flex_roster_close pm pq room ok sparse T (Checks.of_core secure T)

include ph small in
theorem flex_roster :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (rosterGap (C T).radius T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_roster_test pm pq room ok sparse secure)

theorem flex_initial_hit_test (few : ∀ T, UniformSmall (flexMass hh S T (afterInitial (C T).radius T.d))) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (initialHit T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T (initialHit T.d)) fun T ↦
    (C T).pay.flex_initial_hit_close pm pq room ok sparse T (Checks.of_core secure T) (few T)

include ph small in
theorem flex_initial_hit (few : ∀ T, UniformSmall (flexMass hh S T (afterInitial (C T).radius T.d))) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (initialHit T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_initial_hit_test pm pq room ok sparse secure few)

end

theorem flex_bounded_reentry (r : Nat) (T : FlexCase P bits m q)
    (tests : Checks S q
      (flexNear (EditBudget.fixed pq r) (fourRef m q) (.full (fun _ ↦ r+1)) S T))
    (all : flexSupports hh S T (boundedReentry r T.d)) :
    UniformSmall (flexKI S hh T.player) :=
  ((EditBudget.fixed pq r).flex_leaf pm pq room ok sparse T tests).mpr
    ((bounded_roster T.d r).flex_small pm pq room sparse T all)

section
variable {C : RawCase P bits m q → MemberBudget q}
    (secure : Paper.Menu.Core S q reveal (fun A ↦
      rawNear (C A).pay (fourRef m q) (.full (C A).radius) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (C A).pay (fourRef m q) (.full (C A).radius) S A))
include secure extra

theorem raw_roster_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (rosterGap (C A).radius A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A (rosterGap (C A).radius A.d)) fun A ↦
    (C A).pay.raw_roster_close pm pq room ok sparse A (Checks.of_core secure A) (extra A)

include ph small in
theorem raw_roster :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (rosterGap (C A).radius A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_roster_test pm pq room ok sparse secure extra)

theorem raw_initial_hit_test (few : ∀ A, UniformSmall (rawMass hh S A (afterInitial (C A).radius A.d))) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (initialHit A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A (initialHit A.d)) fun A ↦
    (C A).pay.raw_initial_hit_close pm pq room ok sparse A (Checks.of_core secure A) (extra A) (few A)

include ph small in
theorem raw_initial_hit (few : ∀ A, UniformSmall (rawMass hh S A (afterInitial (C A).radius A.d))) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (initialHit A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_initial_hit_test pm pq room ok sparse secure extra few)

end

theorem raw_bounded_reentry (r : Nat) (A : RawCase P bits m q)
    (tests : Checks S q
      (rawNear (EditBudget.fixed pq r) (fourRef m q) (.full (fun _ ↦ r+1)) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (EditBudget.fixed pq r) (fourRef m q) (.full (fun _ ↦ r+1)) S A))
    (all : rawSupports hh S A (boundedReentry r A.d)) :
    UniformSmall (rawKI S hh A.player q) :=
  ((EditBudget.fixed pq r).raw_leaf pm pq room ok sparse A tests extra).mpr
    ((bounded_roster A.d r).raw_small pm pq room sparse A all)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
