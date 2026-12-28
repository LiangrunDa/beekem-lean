module

public import Proofs.BeeKEM.Security.PhasePrivateWindowLastGrowth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last.Growth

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

theorem raw_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (Window.raw hh S room (plainOnly q A) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (Window.raw hh S room (plainOnly q A) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (Window.raw hh S room (plainOnly q A) unit)))
    (active : RawFast q A)
    (test : Adequate (q := q) hh S (fun _ ↦ Data.unchanged) r
      (fun j z _ ↦ rawPlayer q A j z)) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki : UniformSmall (rawKI S hh A q) := by
    rw [← raw_ki]
    apply Window.Growth.raw_secure hh S room (plainOnly q A) ok pm pq ph pr pu hk se out (raw_ready A pq active)
    exact (adequate_iff (q := q) hh S (fun _ ↦ Data.unchanged) r
      (fun j z _ ↦ rawPlayer q A j z) _ (fun a j z ↦ funext fun t ↦ fixed_raw a A q j z)).mp test
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨ki,rel,raw_score S hh A ki rel⟩

theorem flex_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (Window.flex hh S room (tagOnly T) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (Window.flex hh S room (tagOnly T) unit)))
    (active : FlexFast T)
    (test : Adequate hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki : UniformSmall (flexKI S hh T) := by
    rw [← flex_ki]
    apply Window.Growth.flex_secure hh S room (tagOnly T) ok pm pq ph pr pu hk se (flex_ready T pq active)
    exact (adequate_iff (q := q) hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
      (flexPlayer T) _ (fun a j z ↦ funext fun t ↦ fixed_flex a T j z t)).mp test
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨ki,rel,flex_score S hh T ki rel⟩

theorem raw_sublinear
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (Window.raw hh S room (plainOnly q A) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (Window.raw hh S room (plainOnly q A) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (Window.raw hh S room (plainOnly q A) unit)))
    (active : RawFast q A)
    (test : Sublinear (q := q) hh S (fun _ ↦ Data.unchanged) r
      (fun j z _ ↦ rawPlayer q A j z)) :
    RawSecure hh S A q := by
  exact raw_main hh S room A ok pm pq ph pr pu correct hk se out active (test.adequate pm pq)

theorem flex_sublinear
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (Window.flex hh S room (tagOnly T) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (Window.flex hh S room (tagOnly T) unit)))
    (active : FlexFast T)
    (test : Sublinear hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)) :
    FlexSecure hh S T := by
  exact flex_main hh S room T ok pm pq ph pr pu correct hk se active (test.adequate pm pq)

end Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last.Growth
