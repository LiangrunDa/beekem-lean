module

public import Proofs.BeeKEM.Security.SelectLevelsFocusOutside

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

variable (u : Spot.Test m q) (G : Grouping m q) {p : PublicEvent m}

section
variable (T : FlexCase P bits m q) (read : Spot.Reads u T.d p) (sparse : ActiveSparse S)
    (tests : ∀ j, Checks S q (flexFocus pq u G hh S T j))
include read sparse tests

theorem flex_focus_bound (focus : Attention.Focus (flexLaw hh S T) T.d p) :
    WindowSmall q (Spot.variation T.d (Spot.portion T.d p) G (flexScore hh S T)) := by
  have all : Spot.Tracks (flexLaw hh S T) T.d p G (flexScore hh S T) :=
    Spot.tracks read (flex_additive hh S T) fun b ↦
      flex_pool_small pm pq room ok (Attention.sweep (flexLaw hh S T) T.d b)
        u G T sparse (fun j ↦ tests (b,j))
  exact all.small (flex_dominated hh S T) focus

theorem flex_focus_close (focus : Attention.Focus (flexLaw hh S T) T.d p) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (Spot.unpaid T.d p) z (clipped q z k)) := by
  let C := Attention.sweep (flexLaw hh S T) T.d 0
  let gate := Spot.pool T.d G (flexScore hh S T) C u false
  have base := flex_spot_close (hh := hh) pm pq room ok C gate T sparse false
    (tests (0,false,false))
  rw [Spot.base_eq] at base
  have small := flex_focus_bound pm pq room ok u G T read sparse tests focus
  exact close_trans (close_trans base (Spot.remove_portion (flex_additive hh S T) small))
    ((Spot.actual_outside T.d p).flex_active pm pq room sparse T)

omit sparse tests in
theorem flex_focus_player (secure : WithRegistration S q reveal (flexFocus pq u G hh S T))
    (yes : Attention.Regional bits T.d (flexMass hh S T) p) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (Spot.unpaid T.d p)) := by
  obtain ⟨core,low⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,(flex_focus_close pm pq room ok u G T read low (Checks.of_core core)
    (((flex_compares hh S T).regional pm pq).mpr yes)).iff_small,window_iff]

end

section
variable (A : RawCase P bits m q) (read : Spot.Reads u A.d p) (sparse : ActiveSparse S)
    (tests : ∀ j, Checks S q (rawFocus pq u G hh S A j))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e (focusRoot pq u G hh S A j))
include read sparse tests extra

theorem raw_focus_bound (focus : Attention.Focus (rawLaw hh S A) A.d p) :
    WindowSmall q (Spot.variation A.d (Spot.portion A.d p) G (rawScore hh S A)) := by
  have all : Spot.Tracks (rawLaw hh S A) A.d p G (rawScore hh S A) :=
    Spot.tracks read (raw_additive hh S A) fun b ↦
      raw_pool_small pm pq room ok (Attention.sweep (rawLaw hh S A) A.d b)
        u G A sparse (fun j ↦ tests (b,j)) (fun j ↦ extra (b,j))
  exact all.small (raw_dominated hh S A) focus

theorem raw_focus_close (focus : Attention.Focus (rawLaw hh S A) A.d p) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (Spot.unpaid A.d p) z (clipped q z k)) := by
  let C := Attention.sweep (rawLaw hh S A) A.d 0
  let gate := Spot.pool A.d G (rawScore hh S A) C u false
  have base := raw_spot_close (hh := hh) pm pq room ok C gate A sparse false
    (tests (0,false,false)) (extra (0,false,false))
  rw [Spot.base_eq] at base
  have small := raw_focus_bound pm pq room ok u G A read sparse tests extra focus
  exact close_trans (close_trans base (Spot.remove_portion (raw_additive hh S A) small))
    ((Spot.actual_outside A.d p).raw_active pm pq room sparse A)

omit sparse tests in
theorem raw_focus_player (secure : WithRegistration S q reveal (rawFocus pq u G hh S A))
    (yes : Attention.Regional bits A.d (rawMass hh S A) p) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (Spot.unpaid A.d p)) := by
  obtain ⟨core,low⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,(raw_focus_close pm pq room ok u G A read low (Checks.of_core core) extra
    (((raw_compares hh S A).regional pm pq).mpr yes)).iff_small,window_iff]

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
