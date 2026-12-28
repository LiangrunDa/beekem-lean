module

public import Proofs.BeeKEM.Security.SelectLevelsBalanceClose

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

open Attention (missed noEdit)
open FinalTests (ByGroups)

section
variable (C : FlexCase P bits m q → References m q)
    (secure : WithRegistration S q reveal (fun T ↦
      flexNear (EditBudget.fixed pq 0) (C T) noEdit S T))
include secure

theorem flex_by_catalog_test :
    Target.FlexTest hh S m q ↔ ∀ T,
      ByGroups T.d (flexScore hh S T) (overdue T.d) ∧
      ByGroups T.d (flexScore hh S T) (missed T.d (C T)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine ⟨fun yes T ↦ FinalTests.flex_catalog pm pq room sparse yes T (C T),fun all ↦ ?_⟩
  refine (flex_separate_test pm pq room sparse (fun T ↦ missed T.d (C T))
    (fun T ↦ flex_catalog_close pm pq room ok sparse (C T) T
      (Checks.of_core core T))).mpr fun T ↦ ?_
  exact ⟨(all T).1.total (flex_additive hh S T),(all T).2.total (flex_additive hh S T)⟩

include ph small in
theorem flex_by_catalog :
    FlexAll hh S m q ↔ ∀ T,
      ByGroups T.d (flexScore hh S T) (overdue T.d) ∧
      ByGroups T.d (flexScore hh S T) (missed T.d (C T)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_by_catalog_test pm pq room ok C secure)

end

section
variable (C : RawCase P bits m q → References m q)
    (secure : WithRegistration S q reveal (fun A ↦
      rawNear (EditBudget.fixed pq 0) (C A) noEdit S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (EditBudget.fixed pq 0) (C A) noEdit S A))
include secure extra

theorem raw_by_catalog_test :
    Target.RawTest hh S m q ↔ ∀ A,
      ByGroups A.d (rawScore hh S A) (overdue A.d) ∧
      ByGroups A.d (rawScore hh S A) (missed A.d (C A)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine ⟨fun yes A ↦ FinalTests.raw_catalog pm pq room sparse yes A (C A),fun all ↦ ?_⟩
  refine (raw_separate_test pm pq room sparse (fun A ↦ missed A.d (C A))
    (fun A ↦ raw_catalog_close pm pq room ok sparse (C A) A
      (Checks.of_core core A) (extra A))).mpr fun A ↦ ?_
  exact ⟨(all A).1.total (raw_additive hh S A),(all A).2.total (raw_additive hh S A)⟩

include ph small in
theorem raw_by_catalog :
    RawAll hh S m q ↔ ∀ A,
      ByGroups A.d (rawScore hh S A) (overdue A.d) ∧
      ByGroups A.d (rawScore hh S A) (missed A.d (C A)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_by_catalog_test pm pq room ok C secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
