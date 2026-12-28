module

public import Proofs.BeeKEM.Security.PhasePrivateCounted
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredFair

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

open Filtered.Direct (cuts schedule)

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (power : PolyBound (fun z ↦ 2^(q z+1)))

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem fair_supported
    {S' : ∀ z, Sources (P z) Unit}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q}
    (lim : ∀ i z a, Game.QueryBound (X i z a) (q z+1)) :
    Supported r (Filtered.Fair.base bits N pm pq power) J hh K e S' f X := by
  apply Supported.exact
  intro d
  refine ⟨(),fun i ↦ ?_⟩
  exact Filtered.Rounds.Supported.attains (lim i)
    (Filtered.Rounds.Full.supported (Filtered.Fair.full (lim i)))
    (B := fun z ↦ 2^(q z+1)) (fun _ ↦ by positivity) d

include ok pm pq ph pr pu

theorem raw_fair (correct : Negligible S.error)
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw (schedule q) hh S room A (Filtered.Fair.directory bits (fun _ ↦ 1) pm pq power) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw (schedule q) hh S room A (Filtered.Fair.directory bits (fun _ ↦ 1) pm pq power) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw (schedule q) hh S room A (Filtered.Fair.directory bits (fun _ ↦ 1) pm pq power) unit)))
    (active : RawFast q A) :
    RawSecure hh S A q ↔ Tally.FiniteBalance q
      (direct (q := q) S hh (fun _ ↦ Data.unchanged) (fun i z _ ↦ rawPlayer q A i z) r) :=
  (raw_filtered (U := Filtered.Fair.base bits (fun _ ↦ 1) pm pq power) (schedule q) hh S room A
    ok pm pq ph (PolyBound.const 1) pr pu (Grouped.Meter.whole_timely q)
    (Filtered.Fair.sameTraining bits (fun _ ↦ 1) pm pq power) correct hk se out active
    (fair_supported hh pm pq power (fun i z _ ↦ Actor.originals_limit q (fix A i) z))).trans
    (direct_iff S hh _ _ r (fun i z _ ↦ Actor.originals_limit q (fix A i) z) (cuts q))

theorem flex_fair (correct : Negligible S.error)
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex (schedule q) hh S room T (Filtered.Fair.directory bits (fun _ ↦ 1) pm pq power) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex (schedule q) hh S room T (Filtered.Fair.directory bits (fun _ ↦ 1) pm pq power) unit)))
    (active : FlexFast T) :
    FlexSecure hh S T ↔ Tally.FiniteBalance q
      (direct (q := q) S hh (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T) r) :=
  (flex_filtered (U := Filtered.Fair.base bits (fun _ ↦ 1) pm pq power) (schedule q) hh S room T
    ok pm pq ph (PolyBound.const 1) pr pu (Grouped.Meter.whole_timely q)
    (Filtered.Fair.sameTraining bits (fun _ ↦ 1) pm pq power) correct hk se active
    (fair_supported hh pm pq power (fun i ↦ Actor.tagged_limit (fix T i)))).trans
    (direct_iff S hh _ _ r (fun i ↦ Actor.tagged_limit (fix T i)) (cuts q))

end Proofs.BeeKEM.Security.Live.Phase.Private
