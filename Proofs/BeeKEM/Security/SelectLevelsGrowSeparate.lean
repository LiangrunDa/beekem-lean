module

public import Proofs.BeeKEM.Security.SelectLevelsGrowPortion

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

theorem WindowSmall.cancel {x y : Amount} (first : WindowSmall q x)
    (sum : WindowSmall q (fun z k ↦ x z k + y z k)) : WindowSmall q y := by
  have neg : WindowSmall q (fun z k ↦ -x z k) := by
    obtain ⟨ε,a,b⟩ := first
    exact ⟨ε,a,fun z k pos le ↦ by simpa only [abs_neg] using b z k pos le⟩
  simpa only [neg_add_cancel_left] using neg.plus sum

include pm pq room

theorem flex_separate_test (sparse : ActiveSparse S)
    (r : FlexCase P bits m q → PublicEvent m)
    (near : ∀ T, Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexPair hh S T (r T) z (clipped q z k))) :
    Target.FlexTest hh S m q ↔ ∀ T,
      WindowSmall q (flexEvent hh S T (overdue T.d)) ∧
      WindowSmall q (flexEvent hh S T (r T)) := by
  have pair := flex_test_close (fun T ↦ flexPair hh S T (r T)) near
  constructor
  · intro yes T
    have late := FinalTests.flex_late pm pq room sparse yes T
    exact ⟨late,late.cancel (pair.mp yes T)⟩
  exact fun yes ↦ pair.mpr fun T ↦ (yes T).1.plus (yes T).2

include ph small ok in
theorem flex_separate (sparse : ActiveSparse S)
    (r : FlexCase P bits m q → PublicEvent m)
    (near : ∀ T, Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexPair hh S T (r T) z (clipped q z k))) :
    FlexAll hh S m q ↔ ∀ T,
      WindowSmall q (flexEvent hh S T (overdue T.d)) ∧
      WindowSmall q (flexEvent hh S T (r T)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_separate_test pm pq room sparse r near)

theorem raw_separate_test (sparse : ActiveSparse S)
    (r : RawCase P bits m q → PublicEvent m)
    (near : ∀ A, Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawPair hh S A (r A) z (clipped q z k))) :
    Target.RawTest hh S m q ↔ ∀ A,
      WindowSmall q (rawEvent hh S A (overdue A.d)) ∧
      WindowSmall q (rawEvent hh S A (r A)) := by
  have pair := raw_test_close (fun A ↦ rawPair hh S A (r A)) near
  constructor
  · intro yes A
    have late := FinalTests.raw_late pm pq room sparse yes A
    exact ⟨late,late.cancel (pair.mp yes A)⟩
  exact fun yes ↦ pair.mpr fun A ↦ (yes A).1.plus (yes A).2

include ph small ok in
theorem raw_separate (sparse : ActiveSparse S)
    (r : RawCase P bits m q → PublicEvent m)
    (near : ∀ A, Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawPair hh S A (r A) z (clipped q z k))) :
    RawAll hh S m q ↔ ∀ A,
      WindowSmall q (rawEvent hh S A (overdue A.d)) ∧
      WindowSmall q (rawEvent hh S A (r A)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_separate_test pm pq room sparse r near)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
