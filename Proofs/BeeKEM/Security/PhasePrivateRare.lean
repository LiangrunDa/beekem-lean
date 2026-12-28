module

public import Proofs.BeeKEM.Security.PhasePrivateStop
public import Proofs.BeeKEM.Security.PhasePrivateNever

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount)

open Randomize (product)
open Common
open Oracle
open Phase.Meter (rawCollect flexCollect rawCollect_steps flexCollect_steps)

open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.FixedCoins (Algorithm Algorithms)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter.Actor (originals tagged)
open Randomize.Meter (Mode)
open Joint.Meter (simulate)
open Learning.Meter (every_valid)

variable {P : Nat → Suite} {bits m q h N r : Nat → Nat} {σ : Nat → Type}
    {J : Cuts q N} {ι : Type*}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (D : Schedules J) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (c : Algorithm bits m q N) (d : Nat)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Residual (rawTotal flexTotal magnitude)
open Randomize (product)
open Learning.Joint (perStage)
open Learning.BatchFit.Prune.Sampling.Unary (residual)
open Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)

open Oracle.RandomBits (SameTraining)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {U : Algorithms ι bits m q N} {unit : Nat → Nat}

open Filtered.Direct (schedule)
open Traffic.LongWindow (plain without)
open Learning.Teach.Meter (Catalog)

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (correct : Negligible S.error)

include ok pm pq ph pr pu correct

theorem raw_rare
    (hk : ∀ b, RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw (schedule q) hh S room (rawStop A q b) (plain bits pm pq) unit))))
    (se : ∀ b, RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw (schedule q) hh S room (rawStop A q b) (plain bits pm pq) unit)))
    (out : ∀ b, RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw (schedule q) hh S room (rawStop A q b) (plain bits pm pq) unit)))
    (active : RawFast q A)
    (rare : UniformSmall (rawRisk S hh A q)) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have adv : UniformSmall (rawKI S hh A q) := by
    apply raw_stop_bound S hh A rare
    intro b
    exact (raw_never hh S room (rawStop A q b) ok pm pq ph pr pu correct
      (hk b) (se b) (out b) (active.stop b)
      (fun z u ↦ Stop.never b (A z u).value _)).1
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq (hk false) correct)
  exact ⟨adv,rel,raw_score S hh A adv rel⟩

theorem flex_rare
    (hk : ∀ b, RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex (schedule q) hh S room (flexStop T b) (plain bits pm pq) unit))))
    (se : ∀ b, RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex (schedule q) hh S room (flexStop T b) (plain bits pm pq) unit)))
    (active : FlexFast T)
    (rare : UniformSmall (flexRisk S hh T)) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have adv : UniformSmall (flexKI S hh T) := by
    apply flex_stop_bound S hh T rare
    intro b
    exact (flex_never hh S room (flexStop T b) ok pm pq ph pr pu correct
      (hk b) (se b) (active.stop b)
      (fun z u tags ↦ Stop.never b ((T z u).value tags).value _)).1
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq (hk false) correct)
  exact ⟨adv,rel,flex_score S hh T adv rel⟩

end Proofs.BeeKEM.Security.Live.Phase.Private
