module

public import Proofs.BeeKEM.Security.PhasePrivatePrune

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

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK] in
theorem span_short (ok : S.Fast) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (pn : Lottery.Short N) :
    Lottery.Short (BatchFit.slots bits m q N (S.T.width m q h) c.groups c.width d) :=
  (Learning.Meter.short_size
    (Learning.Meter.width_short ok.bits pq ((S.fast ok).short pm pq ph))
      (trials_poly pm pq c.few c.small d)).mul
      (Phase.Meter.width_short ok.bits pq pn c.few.clog_two)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {U : Algorithms ι bits m q N} {unit : Nat → Nat}

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pr : PolyBound r) (pu : PolyBound unit) (load : Timely D)
    (st : ∀ j d, SameTraining (U j d).plan J P h)

include ok pm pq ph pn pr pu load st

theorem raw_reduction (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw D hh S room A U unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw D hh S room A U unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw D hh S room A U unit)))
    (active : RawFast q A) (i : ι) (d : Nat) :
    Residual.Close (perStage N (totalRaw m q h hh S A))
      (restRaw hh S (U i d) d A J) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable := raw_directory D hh S room A U unit st
  have key := hk.full pq (S.fast ok) S.law (RandomBits.Unary.add_checker (stable.keys_stabilize S.S))
  have enc := se.full pq (S.fast ok) S.law (stable.ciphers_stabilize S.S)
  have pub := out.full pq (S.fast ok) S.law ok.bits (stable.outputs_stabilize S.S S.e)
  have entry := RandomBits.Original.at_entry S.independent (Average.Honest.core key)
    enc pub (i,d) (S.fast ok) S.law ok.bits pm pq
  let c := U i d
  have inner := raw_inner D hh S room c d A ok pm pq ph pn.clog_two load active
  obtain ⟨G,fit⟩ := raw_permits (D := rawTests hh S c d A J)
    A pr active.1 pm pq ph (span_short S c d ok pm pq ph pn.clog_two) pu
    (rawCode D hh S room c d A) inner entry
  exact raw_prune hh S room c d A pm pq ph G fit

theorem flex_reduction (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex D hh S room T U unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex D hh S room T U unit)))
    (active : FlexFast T) (i : ι) (d : Nat) :
    Residual.Close (perStage N (totalFlex hh S T))
      (restFlex hh S (U i d) d T J) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable := flex_directory D hh S room T U unit st
  have key := hk.full pq (S.fast ok) S.law (RandomBits.Unary.add_checker (stable.keys_stabilize S.S))
  have enc := se.full pq (S.fast ok) S.law (stable.ciphers_stabilize S.S)
  have entry := RandomBits.Tagged.at_entry S.independent S.uniformKey (Average.Honest.core key)
    enc (i,d) (S.fast ok) S.law ok.bits pm pq
  let c := U i d
  have inner := flex_inner D hh S room c d T ok pm pq ph pn.clog_two load active
  obtain ⟨G,fit⟩ := flex_permits (D := flexTests hh S c d T J)
    T pr active.1 pm pq ph (span_short S c d ok pm pq ph pn.clog_two) pu
    (flexCode D hh S room c d T) inner entry
  exact flex_prune hh S room c d T pm pq ph G fit

end Proofs.BeeKEM.Security.Live.Phase.Private
