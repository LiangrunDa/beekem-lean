module

public import Proofs.BeeKEM.Security.SelectLevelsRegistrationAll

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

variable {R : Nat → Nat} (D : EditBudget q R) (C : References m q) (th : Threshold R)
    {p r : PublicEvent m}

section
variable (T : FlexCase P bits m q)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexNear D C th S T))
include secure

theorem flex_registered_iff (between : BetweenEvents q p (C.pending th T.d) r)
    (few : SmallOn bits (flexMass hh S T r)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T p) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,(flex_active_close pm pq room sparse ok D C th T
    (Checks.of_core core ()) between few).iff_small,window_iff]

theorem flex_registered_player (between : BetweenEvents q (overdue T.d) (C.pending th T.d) r)
    (few : SmallOn bits (flexMass hh S T r))
    (good : SmallOn bits (flexMass hh S T (exceptFor (reviewed T.d)))) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (flex_registered_iff pm pq room ok D C th T secure between few).mpr
    (flex_of_on T ((reviewed_sub T.d).flex_on pm pq room sparse T good))

end

section
variable (A : RawCase P bits m q)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawNear D C th S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (nearRoot D C th S A))
include secure extra

theorem raw_registered_iff (between : BetweenEvents q p (C.pending th A.d) r)
    (few : SmallOn bits (rawMass hh S A r)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A p) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,(raw_active_close pm pq room sparse ok D C th A
    (Checks.of_core core ()) extra between few).iff_small,window_iff]

theorem raw_registered_player (between : BetweenEvents q (overdue A.d) (C.pending th A.d) r)
    (few : SmallOn bits (rawMass hh S A r))
    (good : SmallOn bits (rawMass hh S A (exceptFor (reviewed A.d)))) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (raw_registered_iff pm pq room ok D C th A secure extra between few).mpr
    (raw_of_on A ((reviewed_sub A.d).raw_on pm pq room sparse A good))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
