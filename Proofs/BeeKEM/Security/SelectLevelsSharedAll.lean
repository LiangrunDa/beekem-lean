module

public import Proofs.BeeKEM.Security.SelectLevelsSharedPlayer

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

open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

section
variable (B : FlexCase P bits m q → Sharing.Labels m)
    (pairs : ∀ T : FlexCase P bits m q, FlexShared hh S T (Attention.eligible T.d) (B T))
    (secure : WithRegistration S q reveal (fun T : FlexCase P bits m q ↦
      flexSharedMenu pq S T (Sharing.menu (flexLaw hh S T) T.d (Attention.eligible T.d) (B T))))
include pairs secure

theorem flex_shared_test_iff :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine flex_test_close (fun T ↦ flexEvent hh S T (overdue T.d)) fun T ↦ ?_
  exact flex_shared_close pm pq room ok T _ _ (fun _ _ _ _ _ _ h ↦ h)
    (pairs T) sparse (Checks.of_core core T)

include ph small in
theorem flex_shared_all_iff :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_shared_test_iff pm pq room ok B pairs secure)

end

section
variable (B : FlexCase P bits m q → Sharing.Labels m)
    (pairs : ∀ T : FlexCase P bits m q, FlexShared hh S T (Shapes.needs T.d) (B T))
    (secure : WithRegistration S q reveal (fun T : FlexCase P bits m q ↦
      flexSharedMenu pq S T (Sharing.menu (flexLaw hh S T) T.d (Shapes.needs T.d) (B T))))
include pairs secure

theorem flex_shared_test :
    Target.FlexTest hh S m q := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  intro d σ player fast before
  let T : FlexCase P bits m q := ⟨σ,d,player,fast,before⟩
  exact flex_shared_schedule pm pq room ok T _ sparse (Checks.of_core core T)
    ((flex_compares hh S T).small.mp ((flex_shared_thin hh S T _ _ (pairs T)).few pm pq))

include ph small in
theorem flex_shared :
    FlexAll hh S m q :=
  (Target.flex_all pm ok.bits pq ph room small).mpr
    (flex_shared_test pm pq room ok B pairs secure)

end

section
variable (B : RawCase P bits m q → Sharing.Labels m)
    (pairs : ∀ A : RawCase P bits m q, RawShared hh S A (Attention.eligible A.d) (B A))
    (secure : WithRegistration S q reveal (fun A : RawCase P bits m q ↦
      rawSharedMenu pq S A (Sharing.menu (rawLaw hh S A) A.d (Attention.eligible A.d) (B A))))
    (extra : ∀ A : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (sharedRoot pq S A (Sharing.menu (rawLaw hh S A) A.d (Attention.eligible A.d) (B A))))
include pairs secure extra

theorem raw_shared_test_iff :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine raw_test_close (fun A ↦ rawEvent hh S A (overdue A.d)) fun A ↦ ?_
  exact raw_shared_close pm pq room ok A _ _ (fun _ _ _ _ _ _ h ↦ h)
    (pairs A) sparse (Checks.of_core core A) (extra A)

include ph small in
theorem raw_shared_all_iff :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_shared_test_iff pm pq room ok B pairs secure extra)

end

section
variable (B : RawCase P bits m q → Sharing.Labels m)
    (pairs : ∀ A : RawCase P bits m q, RawShared hh S A (Shapes.needs A.d) (B A))
    (secure : WithRegistration S q reveal (fun A : RawCase P bits m q ↦
      rawSharedMenu pq S A (Sharing.menu (rawLaw hh S A) A.d (Shapes.needs A.d) (B A))))
    (extra : ∀ A : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (sharedRoot pq S A (Sharing.menu (rawLaw hh S A) A.d (Shapes.needs A.d) (B A))))
include pairs secure extra

theorem raw_shared_test :
    Target.RawTest hh S m q := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  intro d σ player fast before
  let A : RawCase P bits m q := ⟨σ,d,player,fast,before⟩
  exact raw_shared_schedule pm pq room ok A _ sparse (Checks.of_core core A) (extra A)
    ((raw_compares hh S A).small.mp ((raw_shared_thin hh S A _ _ (pairs A)).few pm pq))

include ph small in
theorem raw_shared :
    RawAll hh S m q :=
  (Target.raw_all pm ok.bits pq ph room small).mpr
    (raw_shared_test pm pq room ok B pairs secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
