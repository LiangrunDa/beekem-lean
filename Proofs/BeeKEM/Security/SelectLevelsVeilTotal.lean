module

public import Proofs.BeeKEM.Security.SelectLevelsVeilFamily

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexGap (z k : Nat) (p : Veil.Plan (User (m z))) : ℝ :=
  diff (Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
    (fun ids ↦ Veil.limit p (flexPlayer T.player 0 z ids)) k)

noncomputable def rawGap (z k : Nat) (p : Veil.Plan (User (m z))) : ℝ :=
  diff (Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z)
    (Veil.limit p (rawPlayer q A.player 0 z)) k)

variable (u : Policy m) (w : Nat → Nat) (z : Nat)

theorem flex_total :
    totalFlex hh S (tagged u w T.player) z (w z) = flexGap hh S T z (w z) (u.plan z) := by
  unfold totalFlex
  rw [one_tape,Residual.flexTotal,flex_player,Veil.flex_rate]
  rfl

theorem raw_total :
    totalRaw m q h hh S (original u w A.player) z (w z) = rawGap hh S A z (w z) (u.plan z) := by
  unfold totalRaw
  rw [one_tape,Residual.rawTotal,raw_player,Veil.raw_rate]
  rfl

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh S} (pq : PolyBound q)

theorem flex_of_small
    (bound : UniformSmall (flexKI S hh (tagged u w T.player)))
    (pos : ∀ z, 1 ≤ w z) :
    Negligible (fun z ↦ ENNReal.ofReal |flexGap hh S T z (w z) (u.plan z)|) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq] at bound
  simpa only [magnitude,flex_total] using bound.schedule w pos

include pq in
theorem flex_all (all : Target.FlexTest hh S m q) :
    UniformSmall (magnitude fun z k ↦ flexGap hh S T z k (u.plan z)) := by
  apply UniformSmall.iff_schedules.mpr
  intro t pos
  exact flex_of_small T u t (all T.d (tagged u t T.player)
    (flex_fast pq T.fast u t) (flex_before T.before u t)) pos

theorem raw_of_small
    (bound : UniformSmall (rawKI S hh (original u w A.player) q))
    (pos : ∀ z, 1 ≤ w z) :
    Negligible (fun z ↦ ENNReal.ofReal |rawGap hh S A z (w z) (u.plan z)|) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq] at bound
  simpa only [magnitude,raw_total] using bound.schedule w pos

include pq in
theorem raw_all (all : Target.RawTest hh S m q) :
    UniformSmall (magnitude fun z k ↦ rawGap hh S A z k (u.plan z)) := by
  apply UniformSmall.iff_schedules.mpr
  intro t pos
  exact raw_of_small A u t (all A.d (original u t A.player)
    (raw_fast pq A.fast u t) (raw_before A.before u t)) pos

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
