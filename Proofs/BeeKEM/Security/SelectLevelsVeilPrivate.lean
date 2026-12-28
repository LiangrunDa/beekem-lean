module

public import Proofs.BeeKEM.Security.SelectLevelsVeilPrivateCurve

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

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)
variable {r : Nat → Nat}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (pr : PolyBound r)

include pm pq room ok pr

section
variable (secure : Paper.Menu.Core S q reveal (flexWallet (.initial m q) (Varying.positive q) S))
include secure

theorem flex_empty (fast : FlexFast T) :
    UniformSmall (magnitude fun z k ↦ flexCurve hh S T z k (Veil.quiet _)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  have silent : ∀ z i ids, NeverCompromise (flexPlayer (tagged (quiet m) w T) i z ids) := by
    intro z i ids
    rw [flex_player]
    exact Veil.never _
  have bound := flex_no_requests (hh := hh) pm pq room ok pr secure
    (flex_fast pq fast (quiet m) w) silent
  rw [Phase.Private.flex_eq] at bound
  simpa only [magnitude,flex_curve,quiet] using bound.schedule w pos

theorem flex_private_ki (fast : FlexFast T)
    (each : Single (flexCurve hh S T) q) : UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  refine Single.transfer pq each ?_ (flex_last hh S T) (flex_capped hh S T)
  simpa only [magnitude,atRow,flexCurve,Veil.start] using
    flex_empty (hh := hh) pm pq room ok pr secure fast

include ph small in
theorem flex_private_secure (fast : FlexFast T)
    (each : Single (flexCurve hh S T) q) : FlexSecure hh S T :=
  flex_of_height hh hh S room room pm pq ph small T
    (flex_private_ki pm pq room ok pr secure fast each)

end

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra

theorem raw_empty (fast : RawFast q A) :
    UniformSmall (magnitude fun z k ↦ rawCurve hh S q A z k (Veil.quiet _)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  have silent : ∀ z i, NeverCompromise (rawPlayer q (original (quiet m) w A) i z) := by
    intro z i
    rw [raw_player]
    exact Veil.never _
  have bound := raw_no_requests (hh := hh) pm pq room ok pr secure extra
    (raw_fast pq fast (quiet m) w) silent
  rw [Phase.Private.raw_eq] at bound
  simpa only [magnitude,raw_curve,quiet] using bound.schedule w pos

theorem raw_private_ki (fast : RawFast q A)
    (each : Single (rawCurve hh S q A) q) : UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  refine Single.transfer pq each ?_ (raw_last hh S A) (raw_capped hh S A)
  simpa only [magnitude,atRow,rawCurve,Veil.start] using
    raw_empty (hh := hh) pm pq room ok pr secure extra fast

include ph small in
theorem raw_private_secure (fast : RawFast q A)
    (each : Single (rawCurve hh S q A) q) : RawSecure hh S A q :=
  raw_of_height hh hh S room room pm pq ph small A
    (raw_private_ki pm pq room ok pr secure extra fast each)

end

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
