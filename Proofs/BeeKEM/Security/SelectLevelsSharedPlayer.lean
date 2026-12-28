module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSchedule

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
variable (T : FlexCase P bits m q) (B : Sharing.Labels m)

theorem flex_shared_close (p : PublicEvent m) (sub : RealSub q (Attention.eligible T.d) p)
    (okPairs : FlexShared hh S T p B) (sparse : ActiveSparse S)
    (tests : Checks S q (flexSharedMenu pq S T (Sharing.menu (flexLaw hh S T) T.d p B))) :
    Residual.Close (totalFlex hh S T.player) (fun z k ↦ flexEvent hh S T (overdue T.d) z (clipped q z k)) :=
  flex_schedule_close pm pq room ok T _ sparse tests sub
    ((flex_compares hh S T).small.mp ((flex_shared_thin hh S T p B okPairs).few pm pq))

theorem flex_shared_player_iff
    (okPairs : FlexShared hh S T (Attention.eligible T.d) B)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      flexSharedMenu pq S T (Sharing.menu (flexLaw hh S T) T.d (Attention.eligible T.d) B))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have close := flex_shared_close pm pq room ok T B _ (fun _ _ _ _ _ _ h ↦ h)
    okPairs sparse (Checks.of_core core ())
  rw [Phase.Private.flex_eq,close.iff_small,window_iff]

theorem flex_shared_player (okPairs : FlexShared hh S T (Shapes.needs T.d) B)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      flexSharedMenu pq S T (Sharing.menu (flexLaw hh S T) T.d (Shapes.needs T.d) B))) :
    UniformSmall (flexKI S hh T.player) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  exact flex_shared_schedule pm pq room ok T _ sparse (Checks.of_core core ())
    ((flex_compares hh S T).small.mp ((flex_shared_thin hh S T _ B okPairs).few pm pq))

end

section
variable (A : RawCase P bits m q) (B : Sharing.Labels m)

theorem raw_shared_close (p : PublicEvent m) (sub : RealSub q (Attention.eligible A.d) p)
    (okPairs : RawShared hh S A p B) (sparse : ActiveSparse S)
    (tests : Checks S q (rawSharedMenu pq S A (Sharing.menu (rawLaw hh S A) A.d p B)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (sharedRoot pq S A (Sharing.menu (rawLaw hh S A) A.d p B))) :
    Residual.Close (totalRaw m q h hh S A.player) (fun z k ↦ rawEvent hh S A (overdue A.d) z (clipped q z k)) :=
  raw_schedule_close pm pq room ok A _ sparse tests extra sub
    ((raw_compares hh S A).small.mp ((raw_shared_thin hh S A p B okPairs).few pm pq))

theorem raw_shared_player_iff
    (okPairs : RawShared hh S A (Attention.eligible A.d) B)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      rawSharedMenu pq S A (Sharing.menu (rawLaw hh S A) A.d (Attention.eligible A.d) B)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (sharedRoot pq S A (Sharing.menu (rawLaw hh S A) A.d (Attention.eligible A.d) B))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have close := raw_shared_close pm pq room ok A B _ (fun _ _ _ _ _ _ h ↦ h)
    okPairs sparse (Checks.of_core core ()) extra
  rw [Phase.Private.raw_eq,close.iff_small,window_iff]

theorem raw_shared_player (okPairs : RawShared hh S A (Shapes.needs A.d) B)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      rawSharedMenu pq S A (Sharing.menu (rawLaw hh S A) A.d (Shapes.needs A.d) B)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (sharedRoot pq S A (Sharing.menu (rawLaw hh S A) A.d (Shapes.needs A.d) B))) :
    UniformSmall (rawKI S hh A.player q) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  exact raw_shared_schedule pm pq room ok A _ sparse (Checks.of_core core ()) extra
    ((raw_compares hh S A).small.mp ((raw_shared_thin hh S A _ B okPairs).few pm pq))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
