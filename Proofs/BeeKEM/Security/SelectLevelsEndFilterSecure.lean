module

public import Proofs.BeeKEM.Security.SelectLevelsEndFilterFamily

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

namespace FinalTests

open Agreement
open EndFilter (Test wrap scored)

variable {r : Nat → Nat} {d : Target.Selectors m q} {u : Spot.Test m q}
    {w : Nat → Nat} {z k : Nat}

def event (u : Spot.Test m q) : PublicEvent m :=
  fun z k ↦ EndFilter.scored (u.run z k) k

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem flex_total (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : FlexCase P bits m q)
    (u : Spot.Test m q) (w : Nat → Nat) (z : Nat) :
    totalFlex hh S (tagged u w T.player) z (w z) =
      flexEvent hh S T (event u) z (w z) := by
  unfold totalFlex
  rw [one_tape,Residual.flexTotal,flex_player,EndFilter.flex_rate]
  rfl

theorem raw_total (hh : ∀ z, 0 < h z) (S : Setup P bits) (A : RawCase P bits m q)
    (u : Spot.Test m q) (w : Nat → Nat) (z : Nat) :
    totalRaw m q h hh S (original u w A.player) z (w z) =
      rawEvent hh S A (event u) z (w z) := by
  unfold totalRaw
  rw [one_tape,Residual.rawTotal,raw_player,EndFilter.raw_rate]
  rfl

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

theorem flex_all_windows (pq : PolyBound q) (secure : Target.FlexTest hh S m q)
    (T : FlexCase P bits m q) (u : Spot.Test m q) :
    UniformSmall (magnitude (flexEvent hh S T (event u))) := by
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have bound := (secure T.d (tagged u w T.player)
    (flex_fast pq T.fast u pos) (flex_before T.before u w)).schedule w pos
  rw [Phase.Private.flex_eq] at bound
  simpa only [magnitude,flex_total] using bound

theorem raw_all_windows (pq : PolyBound q) (secure : Target.RawTest hh S m q)
    (A : RawCase P bits m q) (u : Spot.Test m q) :
    UniformSmall (magnitude (rawEvent hh S A (event u))) := by
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have bound := (secure A.d (original u w A.player)
    (raw_fast pq A.fast u pos) (raw_before A.before u w)).schedule w pos
  rw [Phase.Private.raw_eq] at bound
  simpa only [magnitude,raw_total] using bound

end FinalTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
