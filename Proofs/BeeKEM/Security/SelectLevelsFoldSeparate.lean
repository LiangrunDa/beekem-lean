module

public import Proofs.BeeKEM.Security.SelectLevelsFoldHigh

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace Threshold

open Varying (height poly_height)
open Registration
open Cuts (Full price)

variable (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)

include room ok

section
variable (secure : WithRegistration S q reveal (flex pm pq pl (Spot.always m q) S))
include secure

theorem flex_separate_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) ∧
      WindowSmall q (flexEvent hh S T (high T.d L)) := by
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  exact Family.flex_separate_test pm pq room sparse (fun T ↦ high T.d L)
    fun T ↦ flex_pair pm pq pl room ok sparse T (tests T)

include ph small in
theorem flex_separate :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) ∧
      WindowSmall q (flexEvent hh S T (high T.d L)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans (flex_separate_test pm pq pl room ok secure)

end

section
variable (secure : WithRegistration S q reveal (raw pm pq pl (Spot.always m q) S))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (root pm pq pl (Spot.always m q) S A))
include secure out

theorem raw_separate_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) ∧
      WindowSmall q (rawEvent hh S A (high A.d L)) := by
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  exact Family.raw_separate_test pm pq room sparse (fun A ↦ high A.d L)
    fun A ↦ raw_pair pm pq pl room ok sparse A (tests A) (out A)

include ph small in
theorem raw_separate :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) ∧
      WindowSmall q (rawEvent hh S A (high A.d L)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans (raw_separate_test pm pq pl room ok secure out)

end

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
