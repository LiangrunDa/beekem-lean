module

public import Proofs.BeeKEM.Security.SelectLevelsCapacityEarly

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

structure CapacityChoice (q : Nat → Nat) where
  radius : Nat → Nat
  budget : Budgeted q radius

include pm pq room ok sparse

section
variable {choice : FlexCase P bits m q → CapacityChoice q}
    (secure : Paper.Menu.Core S q reveal (fun T ↦
      flexRanked ((choice T).budget.guide m) S T))
include secure

theorem flex_capacity_test (few : ∀ T, UniformSmall (flexCrowded S T (choice T).radius)) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (denied T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T (denied T.d)) fun T ↦
    (choice T).budget.flex_capacity_close pm pq room ok sparse T
      (Checks.of_core secure T) (few T)

include ph small

theorem flex_capacity (few : ∀ T, UniformSmall (flexCrowded S T (choice T).radius)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (denied T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_capacity_test pm pq room ok sparse secure few)

end

section
variable {choice : RawCase P bits m q → CapacityChoice q}
    (secure : Paper.Menu.Core S q reveal (fun A ↦
      rawRanked ((choice A).budget.guide m) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (rankedRoot ((choice A).budget.guide m) S A))
include secure extra

theorem raw_capacity_test (few : ∀ A, UniformSmall (rawCrowded S A (choice A).radius)) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (denied A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A (denied A.d)) fun A ↦
    (choice A).budget.raw_capacity_close pm pq room ok sparse A
      (Checks.of_core secure A) (extra A) (few A)

include ph small

theorem raw_capacity (few : ∀ A, UniformSmall (rawCrowded S A (choice A).radius)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (denied A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_capacity_test pm pq room ok sparse secure extra few)

end

section

omit pq
variable (few : Cover.Logarithmic (Cover.need q))

def logChoice : CapacityChoice q :=
  ⟨Cover.need q, Budgeted.atNeed few⟩

section

variable (secure : Paper.Menu.Core S q reveal (fun T : FlexCase P bits m q ↦
      flexRanked ((Budgeted.atNeed few).guide m) S T))
include few secure

theorem flex_log_denied_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (denied T.d)) :=
  flex_capacity_test (choice := fun _ ↦ logChoice few) pm (query_poly few) room ok sparse
    secure (fun T ↦ flexCrowded_zero S T (fun _ ↦ min_le_right ..))

include ph small in
theorem flex_log_denied :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (denied T.d)) :=
  (Target.flex_all pm ok.bits (query_poly few) ph room small).trans
    (flex_log_denied_test pm room ok sparse few secure)

end

section

variable (secure : Paper.Menu.Core S q reveal (fun A : RawCase P bits m q ↦
      rawRanked ((Budgeted.atNeed few).guide m) S A))
    (extra : ∀ A : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (rankedRoot ((Budgeted.atNeed few).guide m) S A))
include few secure extra

theorem raw_log_denied_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (denied A.d)) :=
  raw_capacity_test (choice := fun _ ↦ logChoice few) pm (query_poly few) room ok sparse
    secure extra (fun A ↦ rawCrowded_zero S A (fun _ ↦ min_le_right ..))

include ph small in
theorem raw_log_denied :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (denied A.d)) :=
  (Target.raw_all pm ok.bits (query_poly few) ph room small).trans
    (raw_log_denied_test pm room ok sparse few secure extra)

end

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
