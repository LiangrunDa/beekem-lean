module

public import Proofs.BeeKEM.Security.PhasePrivateCount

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

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pr : PolyBound r) (pu : PolyBound unit) (load : Timely D)
    (st : ∀ j d, SameTraining (U j d).plan J P h)

include ok pm pq ph pn pr pu load st

theorem raw_counted (correct : Negligible S.error)
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw D hh S room A U unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw D hh S room A U unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw D hh S room A U unit)))
    (active : RawFast q A) (i : ι) (d : Nat) :
    RawSecure hh S A q ↔ Tally.FiniteBalance q
      (records S hh (fun _ ↦ Data.unchanged) (fun i z _ ↦ rawPlayer q A i z)
        r (U i d) d J) :=
  (raw_main D hh S room A ok pm pq ph pn pr pu load st correct hk se out active i d).trans
    (count_iff S hh _ _ r (U i d) d (fun i z _ ↦ Actor.originals_limit q (fix A i) z) (st i d))

theorem flex_counted (correct : Negligible S.error)
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex D hh S room T U unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex D hh S room T U unit)))
    (active : FlexFast T) (i : ι) (d : Nat) :
    FlexSecure hh S T ↔ Tally.FiniteBalance q
      (records S hh (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T)
        r (U i d) d J) :=
  (flex_main D hh S room T ok pm pq ph pn pr pu load st correct hk se active i d).trans
    (count_iff S hh _ _ r (U i d) d (fun i ↦ Actor.tagged_limit (fix T i)) (st i d))

end Proofs.BeeKEM.Security.Live.Phase.Private
