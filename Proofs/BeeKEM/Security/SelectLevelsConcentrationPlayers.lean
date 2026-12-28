module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationGame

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
variable (T : FlexCase P bits m q) (seen : flexVisible hh S T)
    (secure : WithRegistration S q reveal
      (flexPrecision T ((flex_visible_iff hh S T pm pq).mp seen) pm pq))
include secure

theorem flex_visible_player_iff :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,(flex_approx_close pm pq room ok T
    ((flex_visible_iff hh S T pm pq).mp seen) sparse (Checks.of_core core)).iff_small,window_iff]

theorem flex_visible_player
    (good : SmallOn bits (flexMass hh S T (exceptFor (reviewed T.d)))) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (flex_visible_player_iff pm pq room ok T seen secure).mpr
    (flex_of_on T ((reviewed_sub T.d).flex_on pm pq room sparse T good))

end

section
variable (A : RawCase P bits m q) (seen : rawVisible hh S A)
    (secure : WithRegistration S q reveal
      (rawPrecision A ((raw_visible_iff hh S A pm pq).mp seen) pm pq))
    (extra : ∀ a, RandomBits.Unary.Root S.S S.T q S.e
      (precisionRoot A ((raw_visible_iff hh S A pm pq).mp seen) pm pq a))
include secure extra

theorem raw_visible_player_iff :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,(raw_approx_close pm pq room ok A
    ((raw_visible_iff hh S A pm pq).mp seen) sparse (Checks.of_core core) extra).iff_small,window_iff]

theorem raw_visible_player
    (good : SmallOn bits (rawMass hh S A (exceptFor (reviewed A.d)))) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (raw_visible_player_iff pm pq room ok A seen secure extra).mpr
    (raw_of_on A ((reviewed_sub A.d).raw_on pm pq room sparse A good))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
