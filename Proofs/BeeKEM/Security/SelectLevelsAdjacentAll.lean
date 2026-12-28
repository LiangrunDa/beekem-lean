module

public import Proofs.BeeKEM.Security.SelectLevelsAdjacentEvents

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
variable {C : FlexCase P bits m q → MemberBudget q} {Q : FlexCase P bits m q → Quota}
    (secure : Paper.Menu.Core S q reveal (fun T ↦
      flexNear (C T).pay ((Q T).refs pm pq) (.full (C T).radius) S T))
include secure

theorem flex_adjacent_test (few : ∀ T, UniformSmall
    (flexMass hh S T ((Q T).undecided (C T).radius T.d))) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (spacing (C T).radius T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T (spacing (C T).radius T.d)) fun T ↦
    close_trans ((C T).pay.flex_near ((Q T).refs pm pq) (.full (C T).radius)
      T pm pq room sparse ok (Checks.of_core secure T))
      (((Q T).between pm pq (C T).radius T.d).flex_close pm pq room sparse T (few T))

include ph small in
theorem flex_adjacent (few : ∀ T, UniformSmall
    (flexMass hh S T ((Q T).undecided (C T).radius T.d))) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (spacing (C T).radius T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_adjacent_test pm pq room ok sparse secure few)

include ph small in
theorem flex_thin (all : ∀ T, flexSupports hh S T ((Q T).thin (C T).radius T.d)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (spacing (C T).radius T.d)) :=
  flex_adjacent pm pq ph room ok small sparse secure fun T ↦
    ((Q T).small_sub (C T).radius T.d).flex_mass pm pq room sparse T (flex_mass_zero hh S T (all T))

end

theorem flex_log_leaves {R r : Nat → Nat} (D : EditBudget q R) (pr : Cover.Logarithmic r)
    (T : FlexCase P bits m q)
    (tests : Checks S q (flexNear D ((Quota.balanced pr).refs pm pq) (.full R) S T))
    (all : flexSupports hh S T (stableLeaves R r T.d)) :
    UniformSmall (flexKI S hh T.player) :=
  (D.flex_near_iff pm pq room ok sparse ((Quota.balanced pr).refs pm pq) (.full R) T tests).mpr
    ((Quota.stable_sub pm pq R T.d pr).flex_small pm pq room sparse T all)

section
variable {C : RawCase P bits m q → MemberBudget q} {Q : RawCase P bits m q → Quota}
    (secure : Paper.Menu.Core S q reveal (fun A ↦
      rawNear (C A).pay ((Q A).refs pm pq) (.full (C A).radius) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (C A).pay ((Q A).refs pm pq) (.full (C A).radius) S A))
include secure extra

theorem raw_adjacent_test (few : ∀ A, UniformSmall
    (rawMass hh S A ((Q A).undecided (C A).radius A.d))) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (spacing (C A).radius A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A (spacing (C A).radius A.d)) fun A ↦
    close_trans ((C A).pay.raw_near ((Q A).refs pm pq) (.full (C A).radius)
      A pm pq room sparse ok (Checks.of_core secure A) (extra A))
      (((Q A).between pm pq (C A).radius A.d).raw_close pm pq room sparse A (few A))

include ph small in
theorem raw_adjacent (few : ∀ A, UniformSmall
    (rawMass hh S A ((Q A).undecided (C A).radius A.d))) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (spacing (C A).radius A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_adjacent_test pm pq room ok sparse secure extra few)

include ph small in
theorem raw_thin (all : ∀ A, rawSupports hh S A ((Q A).thin (C A).radius A.d)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (spacing (C A).radius A.d)) :=
  raw_adjacent pm pq ph room ok small sparse secure extra fun A ↦
    ((Q A).small_sub (C A).radius A.d).raw_mass pm pq room sparse A (raw_mass_zero hh S A (all A))

end

theorem raw_log_leaves {R r : Nat → Nat} (D : EditBudget q R) (pr : Cover.Logarithmic r)
    (A : RawCase P bits m q)
    (tests : Checks S q (rawNear D ((Quota.balanced pr).refs pm pq) (.full R) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot D ((Quota.balanced pr).refs pm pq) (.full R) S A))
    (all : rawSupports hh S A (stableLeaves R r A.d)) :
    UniformSmall (rawKI S hh A.player q) :=
  (D.raw_near_iff pm pq room ok sparse ((Quota.balanced pr).refs pm pq) (.full R) A tests extra).mpr
    ((Quota.stable_sub pm pq R A.d pr).raw_small pm pq room sparse A all)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
