module

public import Proofs.BeeKEM.Security.PhasePrivateIdealPanel
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelPopulation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Ideal

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Residual (magnitude)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {unit : Nat → Nat}
    (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit)

open Phase.Auto (BoundAt)
open Filtered.Direct (cuts)
variable (correct : Negligible S.error)

include ok pm pq ph pr pu correct

theorem raw_rare
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw hh S room A unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw hh S room A unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw hh S room A unit)))
    (active : RawFast q A)
    (test : Training.Panel.RareAvg (q := q) hh S.K S.e S.S (fun _ ↦ Data.unchanged) r
      (fun j z _ ↦ rawPlayer q A j z)) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have lim : ∀ j z (_ : Wide.Slot (q z) → (P z).PK), Game.QueryBound (rawPlayer q A j z) (q z+1) :=
    fun j z _ ↦ Actor.originals_limit q (fix A j) z
  exact raw_main hh S room A ok pm pq ph pr pu correct hk se out active
    ((Training.Panel.rareAvg_iff (A := fun j z _ ↦ rawPlayer q A j z)
      (S.law.exact m q h S.independent) (S.T.positive m q h) pm pq lim).mp test)

theorem flex_rare
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex hh S room T unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex hh S room T unit)))
    (active : FlexFast T)
    (test : Training.Panel.RareAvg hh S.K S.e S.S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact flex_main hh S room T ok pm pq ph pr pu correct hk se active
    ((Training.Panel.rareAvg_iff (A := flexPlayer T) (S.law.exact m q h S.independent)
      (S.T.positive m q h) pm pq (fun j ↦ Actor.tagged_limit (fix T j))).mp test)

end Proofs.BeeKEM.Security.Live.Phase.Private.Ideal
