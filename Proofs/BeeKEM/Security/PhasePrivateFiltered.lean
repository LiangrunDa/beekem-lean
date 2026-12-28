module

public import Proofs.BeeKEM.Security.PhasePrivateMain
public import Proofs.BeeKEM.Security.PhasePrivateSupport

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
    (st : ∀ j d, SameTraining (Filtered.Meter.wrap pm pq U j d).plan J P h)

include ok pm pq ph pn pr pu load st

theorem raw_outside (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw D hh S room A (Filtered.Meter.wrap pm pq U) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw D hh S room A (Filtered.Meter.wrap pm pq U) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw D hh S room A (Filtered.Meter.wrap pm pq U) unit)))
    (active : RawFast q A)
    (scope : Supported r U J hh S.K S.e S.S
      (fun _ ↦ Data.unchanged) (fun i z _ ↦ rawPlayer q A i z)) :
    UniformSmall (rawKI S hh A q) ↔
      UniformSmall (magnitude (Randomize.avg (count r) fun i ↦
        Filtered.outsideScore J hh S.K S.e S.S
          (fun _ ↦ Data.unchanged) (fun z _ ↦ rawPlayer q A i z))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [raw_eq]
  apply Joint.perStage_iff (fun z ↦ (J z).positive) pn
  exact scope.close (fun i z _ ↦ Actor.originals_limit q (fix A i) z)
    (S.T.positive m q h) (S.law.exact m q h S.independent) pm pq
    (raw_reduction (U := Filtered.Meter.wrap pm pq U) D hh S room A ok pm pq ph pn pr pu load st hk se out active)

theorem raw_filtered (correct : Negligible S.error)
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw D hh S room A (Filtered.Meter.wrap pm pq U) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw D hh S room A (Filtered.Meter.wrap pm pq U) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw D hh S room A (Filtered.Meter.wrap pm pq U) unit)))
    (active : RawFast q A)
    (scope : Supported r U J hh S.K S.e S.S
      (fun _ ↦ Data.unchanged) (fun i z _ ↦ rawPlayer q A i z)) :
    RawSecure hh S A q ↔
      UniformSmall (magnitude (Randomize.avg (count r) fun i ↦
        Filtered.outsideScore J hh S.K S.e S.S
          (fun _ ↦ Data.unchanged) (fun z _ ↦ rawPlayer q A i z))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have eq := raw_outside D hh S room A ok pm pq ph pn pr pu load st hk se out active scope
  refine ⟨fun h ↦ eq.mp h.1,fun small ↦ ?_⟩
  have adv := eq.mpr small
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨adv,rel,raw_score S hh A adv rel⟩

theorem flex_outside (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex D hh S room T (Filtered.Meter.wrap pm pq U) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex D hh S room T (Filtered.Meter.wrap pm pq U) unit)))
    (active : FlexFast T)
    (scope : Supported r U J hh S.K S.e S.S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T)) :
    UniformSmall (flexKI S hh T) ↔
      UniformSmall (magnitude (Randomize.avg (count r) fun i ↦
        Filtered.outsideScore J hh S.K S.e S.S
          (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T i))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [flex_eq]
  apply Joint.perStage_iff (fun z ↦ (J z).positive) pn
  exact scope.close (fun i ↦ Actor.tagged_limit (fix T i))
    (S.T.positive m q h) (S.law.exact m q h S.independent) pm pq
    (flex_reduction (U := Filtered.Meter.wrap pm pq U) D hh S room T ok pm pq ph pn pr pu load st hk se active)

theorem flex_filtered (correct : Negligible S.error)
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex D hh S room T (Filtered.Meter.wrap pm pq U) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex D hh S room T (Filtered.Meter.wrap pm pq U) unit)))
    (active : FlexFast T)
    (scope : Supported r U J hh S.K S.e S.S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T)) :
    FlexSecure hh S T ↔
      UniformSmall (magnitude (Randomize.avg (count r) fun i ↦
        Filtered.outsideScore J hh S.K S.e S.S
          (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T i))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have eq := flex_outside D hh S room T ok pm pq ph pn pr pu load st hk se active scope
  refine ⟨fun h ↦ eq.mp h.1,fun small ↦ ?_⟩
  have adv := eq.mpr small
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨adv,rel,flex_score S hh T adv rel⟩

end Proofs.BeeKEM.Security.Live.Phase.Private
