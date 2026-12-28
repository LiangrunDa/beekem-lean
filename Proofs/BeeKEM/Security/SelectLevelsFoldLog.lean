module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWidth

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

variable (pm : PolyBound m) (size : PolyBound (width q))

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
variable (T : FlexCase P bits m q)

theorem flex_clear (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm (width_poly size) size (Spot.always m q) S T))
    (all : flexSupports hh S T (clear T.d)) : UniformSmall (flexKI S hh T.player) :=
  flex_supported pm (width_poly size) size room ok T secure (clear_sub T.d) all

variable (secure : WithRegistration S q reveal
    (flex pm (width_poly size) size (Spot.always m q) S))
include secure

theorem flex_log_test : Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
    WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  apply flex_test_close (fun T ↦ flexEvent hh S T (overdue T.d))
  intro T
  exact close_trans (flex_close pm (width_poly size) size room ok T sparse (tests T))
    ((width_exact T.d).flex_active pm (width_poly size) room sparse T)

include ph small in
theorem flex_log : FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
    WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  (Target.flex_all pm ok.bits (width_poly size) ph room small).trans
    (flex_log_test pm size room ok secure)

end

section
variable (A : RawCase P bits m q)

theorem raw_clear (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm (width_poly size) size (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm (width_poly size) size (Spot.always m q) S A))
    (all : rawSupports hh S A (clear A.d)) : UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm (width_poly size) size room ok A secure out (clear_sub A.d) all

variable (secure : WithRegistration S q reveal
    (raw pm (width_poly size) size (Spot.always m q) S))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (root pm (width_poly size) size (Spot.always m q) S A))
include secure out

theorem raw_log_test : Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
    WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  apply raw_test_close (fun A ↦ rawEvent hh S A (overdue A.d))
  intro A
  exact close_trans (raw_close pm (width_poly size) size room ok A sparse (tests A) (out A))
    ((width_exact A.d).raw_active pm (width_poly size) room sparse A)

include ph small in
theorem raw_log : RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
    WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  (Target.raw_all pm ok.bits (width_poly size) ph room small).trans
    (raw_log_test pm size room ok secure out)

end

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
