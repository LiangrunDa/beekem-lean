module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookLast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ : Nat → Type}

open Pack (Feature Online)
open Pack.Meter (Slicer)
open Pack.Keyed.Meter (Routine)
open Prune.Meter (onlineCost)
open Cost (Tick)
open RandomBits (clipped)
open Filtered.Direct (cuts schedule)

namespace Book

variable (H : Book m q L W) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Residual (magnitude Amount)
open Phase.Auto (BoundAt Estimate)
open scoped ENNReal

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {unit : Nat → Nat}
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (pL : PolyBound L) (fast : H.Fast)

variable (correct : Negligible S.error)
include room ok pm pq ph pr pu pL fast correct

theorem raw_guarded
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw H hh S (Last.plainOnly q A) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw H hh S (Last.plainOnly q A) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw H hh S (Last.plainOnly q A) unit)))
    (active : RawFast q A)
    (test : H.RawMostly hh S r A) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki : UniformSmall (rawKI S hh A q) := by
    rw [← Last.raw_ki]
    apply H.raw_bound hh S (Last.plainOnly q A) room ok pm pq ph pr pu pL fast
      hk se out (Last.raw_ready A pq active)
    rw [H.fold_last hh S (fun _ ↦ Data.unchanged) r
      (fun a j z _ ↦ rawPlayer q (Last.plainOnly q A a) j z)
      (fun a j z _ ↦ Actor.originals_limit q (fix (Last.plainOnly q A a) j) z)
      (X := (fun j z _ ↦ rawPlayer q A j z))
      (fun a j z ↦ funext fun t ↦ Last.fixed_raw a A q j z)]
    exact test
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨ki,rel,raw_score S hh A ki rel⟩

theorem raw_complete
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw H hh S (fun _ ↦ A) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw H hh S (fun _ ↦ A) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw H hh S (fun _ ↦ A) unit)))
    (active : RawFast q A) :
    RawSecure hh S A q ↔
    UniformSmall (magnitude (H.residual hh S (fun _ ↦ Data.unchanged) r (fun _ j z _ ↦ rawPlayer q A j z))) := by
  have iff := H.raw_iff hh S A room ok pm pq ph pr pu pL fast hk se out active
  refine ⟨fun sec ↦ iff.mp sec.1,fun small ↦ ?_⟩
  have ki := iff.mpr small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨ki,rel,raw_score S hh A ki rel⟩

theorem flex_guarded
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex H hh S (Last.tagOnly T) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex H hh S (Last.tagOnly T) unit)))
    (active : FlexFast T)
    (test : H.FlexMostly hh S r T) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki : UniformSmall (flexKI S hh T) := by
    rw [← Last.flex_ki]
    apply H.flex_bound hh S (Last.tagOnly T) room ok pm pq ph pr pu pL fast
      hk se (Last.flex_ready T pq active)
    rw [H.fold_last hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
      (fun a ↦ flexPlayer (Last.tagOnly T a))
      (fun a j ↦ Actor.tagged_limit (fix (Last.tagOnly T a) j))
      (X := (flexPlayer T))
      (fun a j z ↦ funext fun t ↦ Last.fixed_flex a T j z t)]
    exact test
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨ki,rel,flex_score S hh T ki rel⟩

theorem flex_complete
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex H hh S (fun _ ↦ T) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex H hh S (fun _ ↦ T) unit)))
    (active : FlexFast T) :
    FlexSecure hh S T ↔
    UniformSmall (magnitude (H.residual hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun _ ↦ flexPlayer T))) := by
  have iff := H.flex_iff hh S T room ok pm pq ph pr pu pL fast hk se active
  refine ⟨fun sec ↦ iff.mp sec.1,fun small ↦ ?_⟩
  have ki := iff.mpr small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨ki,rel,flex_score S hh T ki rel⟩

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
