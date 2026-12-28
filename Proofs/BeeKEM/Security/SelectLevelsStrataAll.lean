module

public import Proofs.BeeKEM.Security.SelectLevelsStrataCase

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
      flexNear (C T).pay (strataRef m pq) (.full (C T).radius) S T))
include secure

include ph small in
theorem flex_strata_gap :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (strataGap (C T).radius T.d)) := by
  refine (Target.flex_all pm ok.bits pq ph room small).trans ?_
  refine flex_test_close (fun T ↦ flexEvent hh S T (strataGap (C T).radius T.d)) fun T ↦ ?_
  exact close_trans ((C T).pay.flex_near (strataRef m pq) (.full (C T).radius)
    T pm pq room sparse ok (Checks.of_core secure T))
    ((strata_same pq (C T).radius T.d).flex_close pm pq room sparse T)

theorem flex_strata_test (few : ∀ T, UniformSmall (flexMass hh S T (overCost (C T).radius T.d))) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T (overdue T.d)) fun T ↦
    close_trans ((C T).pay.flex_near (strataRef m pq) (.full (C T).radius)
      T pm pq room sparse ok (Checks.of_core secure T))
      ((strata_between pq (C T).radius T.d).flex_close pm pq room sparse T (few T))

include ph small in
theorem flex_strata (few : ∀ T, UniformSmall (flexMass hh S T (overCost (C T).radius T.d))) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_strata_test pm pq room ok sparse secure few)

include ph small in
theorem flex_can_pay (all : ∀ T, flexSupports hh S T (canPay (C T).radius T.d)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_strata pm pq ph room ok small sparse secure fun T ↦
    (cost_sub (C T).radius T.d).flex_mass pm pq room sparse T (flex_mass_zero hh S T (all T))

end

theorem flex_bounded_cut (r b : Nat) (T : FlexCase P bits m q)
    (tests : Checks S q
      (flexNear (EditBudget.fixed pq (b+(2^r-1))) (strataRef m pq) (.full (fun _ ↦ b+(2^r-1)+1)) S T))
    (all : flexSupports hh S T (stableCut r b T.d)) :
    UniformSmall (flexKI S hh T.player) :=
  ((EditBudget.fixed pq (b+(2^r-1))).flex_near_iff pm pq room ok sparse
    (strataRef m pq) (.full (fun _ ↦ b+(2^r-1)+1)) T tests).mpr
    ((cut_sub pq T.d r b).flex_small pm pq room sparse T all)

section
variable {C : RawCase P bits m q → MemberBudget q}
    (secure : Paper.Menu.Core S q reveal (fun A ↦
      rawNear (C A).pay (strataRef m pq) (.full (C A).radius) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (C A).pay (strataRef m pq) (.full (C A).radius) S A))
include secure extra

include ph small in
theorem raw_strata_gap :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (strataGap (C A).radius A.d)) := by
  refine (Target.raw_all pm ok.bits pq ph room small).trans ?_
  refine raw_test_close (fun A ↦ rawEvent hh S A (strataGap (C A).radius A.d)) fun A ↦ ?_
  exact close_trans ((C A).pay.raw_near (strataRef m pq) (.full (C A).radius)
    A pm pq room sparse ok (Checks.of_core secure A) (extra A))
    ((strata_same pq (C A).radius A.d).raw_close pm pq room sparse A)

theorem raw_strata_test (few : ∀ A, UniformSmall (rawMass hh S A (overCost (C A).radius A.d))) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A (overdue A.d)) fun A ↦
    close_trans ((C A).pay.raw_near (strataRef m pq) (.full (C A).radius)
      A pm pq room sparse ok (Checks.of_core secure A) (extra A))
      ((strata_between pq (C A).radius A.d).raw_close pm pq room sparse A (few A))

include ph small in
theorem raw_strata (few : ∀ A, UniformSmall (rawMass hh S A (overCost (C A).radius A.d))) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_strata_test pm pq room ok sparse secure extra few)

include ph small in
theorem raw_can_pay (all : ∀ A, rawSupports hh S A (canPay (C A).radius A.d)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_strata pm pq ph room ok small sparse secure extra fun A ↦
    (cost_sub (C A).radius A.d).raw_mass pm pq room sparse A (raw_mass_zero hh S A (all A))

end

theorem raw_bounded_cut (r b : Nat) (A : RawCase P bits m q)
    (tests : Checks S q
      (rawNear (EditBudget.fixed pq (b+(2^r-1))) (strataRef m pq) (.full (fun _ ↦ b+(2^r-1)+1)) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (EditBudget.fixed pq (b+(2^r-1))) (strataRef m pq) (.full (fun _ ↦ b+(2^r-1)+1)) S A))
    (all : rawSupports hh S A (stableCut r b A.d)) :
    UniformSmall (rawKI S hh A.player q) :=
  ((EditBudget.fixed pq (b+(2^r-1))).raw_near_iff pm pq room ok sparse
    (strataRef m pq) (.full (fun _ ↦ b+(2^r-1)+1)) A tests extra).mpr
    ((cut_sub pq A.d r b).raw_small pm pq room sparse A all)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
