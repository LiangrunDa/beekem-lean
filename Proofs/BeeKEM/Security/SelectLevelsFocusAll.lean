module

public import Proofs.BeeKEM.Security.SelectLevelsFocusClose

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
variable (p : FlexCase P bits m q → PublicEvent m) (u : FlexCase P bits m q → Spot.Test m q)
    (G : FlexCase P bits m q → Grouping m q)
    (read : ∀ T, Spot.Reads (u T) T.d (p T))
    (yes : ∀ T, Attention.Regional bits T.d (flexMass hh S T) (p T))
    (secure : WithRegistration S q reveal
      (fun x : FlexCase P bits m q × Nat × Bool × Bool ↦
        flexFocus pq (u x.1) (G x.1) hh S x.1 x.2))
include read yes secure

theorem flex_focus_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (Spot.unpaid T.d (p T))) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine flex_test_close (fun T ↦ flexEvent hh S T (Spot.unpaid T.d (p T))) fun T ↦ ?_
  exact flex_focus_close pm pq room ok (u T) (G T) T (read T) sparse
    (fun j ↦ Checks.of_core core (T,j))
    (((flex_compares hh S T).regional pm pq).mpr (yes T))

include ph small in
theorem flex_focus :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (Spot.unpaid T.d (p T))) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_focus_test pm pq room ok p u G read yes secure)

end

section
variable (p : RawCase P bits m q → PublicEvent m) (u : RawCase P bits m q → Spot.Test m q)
    (G : RawCase P bits m q → Grouping m q)
    (read : ∀ A, Spot.Reads (u A) A.d (p A))
    (yes : ∀ A, Attention.Regional bits A.d (rawMass hh S A) (p A))
    (secure : WithRegistration S q reveal
      (fun x : RawCase P bits m q × Nat × Bool × Bool ↦
        rawFocus pq (u x.1) (G x.1) hh S x.1 x.2))
    (extra : ∀ (A : RawCase P bits m q) j, RandomBits.Unary.Root S.S S.T q S.e
      (focusRoot pq (u A) (G A) hh S A j))
include read yes secure extra

theorem raw_focus_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (Spot.unpaid A.d (p A))) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine raw_test_close (fun A ↦ rawEvent hh S A (Spot.unpaid A.d (p A))) fun A ↦ ?_
  exact raw_focus_close pm pq room ok (u A) (G A) A (read A) sparse
    (fun j ↦ Checks.of_core core (A,j)) (extra A)
    (((raw_compares hh S A).regional pm pq).mpr (yes A))

include ph small in
theorem raw_focus :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (Spot.unpaid A.d (p A))) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_focus_test pm pq room ok p u G read yes secure extra)

end

theorem flex_visible_groups (G : Grouping m q) (T : FlexCase P bits m q) (seen : flexVisible hh S T)
    (secure : WithRegistration S q reveal (flexFocus pq (Spot.always m q) G hh S T)) :
    WindowSmall q (Spot.variation T.d (Attention.eligible T.d) G (flexScore hh S T)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  rw [← Spot.portion_all T.d]
  exact flex_focus_bound pm pq room ok _ G T (Spot.reads_all T.d) sparse (Checks.of_core core)
    (((flex_compares hh S T).visible.mp seen).focus _)

theorem raw_visible_groups (G : Grouping m q) (A : RawCase P bits m q) (seen : rawVisible hh S A)
    (secure : WithRegistration S q reveal (rawFocus pq (Spot.always m q) G hh S A))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e (focusRoot pq (Spot.always m q) G hh S A j)) :
    WindowSmall q (Spot.variation A.d (Attention.eligible A.d) G (rawScore hh S A)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  rw [← Spot.portion_all A.d]
  exact raw_focus_bound pm pq room ok _ G A (Spot.reads_all A.d) sparse (Checks.of_core core) extra
    (((raw_compares hh S A).visible.mp seen).focus _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
