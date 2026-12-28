module

public import Proofs.BeeKEM.Security.SelectLevelsReserveShort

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

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Forecast

open Lottery.Retry (mean)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def FlexOne (S : Setup P bits) (m q : Nat → Nat) : Prop :=
  ∀ {σ : Nat → Type} (T : Tagged P bits m q σ (fun _ ↦ 0)), FlexFast T →
    Negligible (fun z ↦ flexKI S (Varying.positive q) T z 1)

def RawOne (S : Setup P bits) (m q : Nat → Nat) : Prop :=
  ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ (fun _ ↦ 0)), RawFast q A →
    Negligible (fun z ↦ rawKI S (Varying.positive q) A q z 1)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)

include pm pq

theorem flex_one (pb : PolyBound bits)
    (ok : Target.FlexTest (Varying.positive q) S m q) : FlexOne S m q := by
  intro σ T fast
  exact (ok.all pm pb pq (PolyBound.const 0) T fast).schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)

include room in
theorem flex_entries (one : FlexOne S m (expanded m q)) (T : FlexCase P bits m q) :
    Entries (flexRows hh S T.d T.player) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  intro w d
  have tiny := one _ (flex_fast S.fill w T.d d pm pq T.fast)
  simpa only [Phase.Private.flex_eq,magnitude,flex_total hh S room w T.d d T.before] using tiny

include room in
theorem flex_iff (one : FlexOne S m (expanded m q)) (T : FlexCase P bits m q) {E : Menus m q} (few : Short E) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexRest hh S T.d T.player E) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.flex_eq]
  exact (flex_entries pm pq room one T).iff few (Disclosure.flex_capped hh S T.player)
    (flex_decompose hh S T.d E T.before)

theorem raw_one (pb : PolyBound bits)
    (ok : Target.RawTest (Varying.positive q) S m q) : RawOne S m q := by
  intro σ A fast
  exact (ok.all pm pb pq (PolyBound.const 0) A fast).schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)

include room in
theorem raw_entries (one : RawOne S m (expanded m q)) (A : RawCase P bits m q) :
    Entries (rawRows hh S A.d A.player) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  intro w d
  have tiny := one _ (raw_fast S.fill w A.d d pm pq A.fast)
  simpa only [Phase.Private.raw_eq,magnitude,raw_total hh S room w A.d d A.before] using tiny

include room in
theorem raw_iff (one : RawOne S m (expanded m q)) (A : RawCase P bits m q) {E : Menus m q} (few : Short E) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawRest hh S A.d A.player E) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.raw_eq]
  exact (raw_entries pm pq room one A).iff few (Disclosure.raw_capped hh S A.player)
    (raw_decompose hh S A.d E A.before)

end Forecast

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
