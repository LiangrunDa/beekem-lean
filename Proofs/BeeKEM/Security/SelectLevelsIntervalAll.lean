module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalPlayers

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
variable (J : FlexCase P bits m q → IntervalBudget)
    (few : ∀ T, SmallOn bits (flexMass hh S T (exceptFor ((J T).fits T.d))))
    (secure : WithRegistration S q reveal (fun T ↦
      flexNear (EditBudget.fixed pq 0) ((J T).refs pm pq) (.full (fun _ ↦ 1)) S T))
include few secure

theorem flex_intervals_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine flex_test_close (fun T ↦ flexEvent hh S T (overdue T.d)) fun T ↦ ?_
  exact flex_active_close pm pq room sparse ok (EditBudget.fixed pq 0)
    ((J T).refs pm pq) (.full (fun _ ↦ 1)) T (Checks.of_core core T)
    ((J T).between pm pq _ T.d) (few T)

include ph small in
theorem flex_intervals :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_intervals_test pm pq room ok J few secure)

end

section
variable (J : RawCase P bits m q → IntervalBudget)
    (few : ∀ A, SmallOn bits (rawMass hh S A (exceptFor ((J A).fits A.d))))
    (secure : WithRegistration S q reveal (fun A ↦
      rawNear (EditBudget.fixed pq 0) ((J A).refs pm pq) (.full (fun _ ↦ 1)) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (EditBudget.fixed pq 0) ((J A).refs pm pq) (.full (fun _ ↦ 1)) S A))
include few secure extra

theorem raw_intervals_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine raw_test_close (fun A ↦ rawEvent hh S A (overdue A.d)) fun A ↦ ?_
  exact raw_active_close pm pq room sparse ok (EditBudget.fixed pq 0)
    ((J A).refs pm pq) (.full (fun _ ↦ 1)) A (Checks.of_core core A) (extra A)
    ((J A).between pm pq _ A.d) (few A)

include ph small in
theorem raw_intervals :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_intervals_test pm pq room ok J few secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
