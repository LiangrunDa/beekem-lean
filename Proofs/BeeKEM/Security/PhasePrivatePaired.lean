module

public import Proofs.BeeKEM.Security.PhasePrivateCounted
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPairedPrivate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Paired

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Filtered.Direct (cuts schedule)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

def rawLogs (q : Nat → Nat) (j : Nat) :=
  Ordinary.runs hh S.K S.e (fun _ ↦ Data.unchanged)
    (fun z _ ↦ rawPlayer q A j z) (S.T.draws m q h)

def flexLogs (j : Nat) :=
  Ordinary.runs hh S.K S.e (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T j) (S.T.draws m q h)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {unit : Nat → Nat}
    (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (correct : Negligible S.error)

include ok pm pq ph pr pu correct

theorem raw_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw (schedule q) hh S room A (single bits pm pq) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw (schedule q) hh S room A (single bits pm pq) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw (schedule q) hh S room A (single bits pm pq) unit)))
    (active : RawFast q A)
    (sample : Training.Paired.Counts r (rawLogs hh S A q)) :
    RawSecure hh S A q ↔ Tally.FiniteBalance q
      (direct (q := q) S hh (fun _ ↦ Data.unchanged) (fun i z _ ↦ rawPlayer q A i z) r) := by

  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let lim := fun i z (_ : Wide.Slot (q z) → (P z).PK) ↦ Actor.originals_limit q (fix A i) z
  have fit := (Training.Paired.counts_iff (S.T.positive m q h)).mp sample
  have primitive := raw_reduction (U := single bits pm pq)
    (schedule q) hh S room A ok pm pq ph (PolyBound.const 1) pr pu
    (Grouped.Meter.whole_timely q) (Filtered.VCD.Input.sameTraining bits (fun _ ↦ 1) pm pq)
    hk se out active
  have agree := Training.Paired.Adequate.close (K := S.K) (e := S.e) (hh := hh)
    (f := fun _ ↦ Data.unchanged)
    (A := fun j z _ ↦ rawPlayer q A j z) (cuts q)
    (S.T.positive m q h) (S.law.exact m q h S.independent) lim fit primitive
  have eq := (Joint.perStage_iff (fun z ↦ (cuts q z).positive)
    (PolyBound.const 1) agree).trans
      (direct_iff S hh _ _ r lim (cuts q))
  rw [RawSecure,raw_eq]
  refine ⟨fun h ↦ eq.mp h.1,fun balanced ↦ ?_⟩
  have ki := eq.mpr balanced
  rw [← raw_eq] at ki ⊢
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨ki,rel,raw_score S hh A ki rel⟩

theorem flex_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex (schedule q) hh S room T (single bits pm pq) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex (schedule q) hh S room T (single bits pm pq) unit)))
    (active : FlexFast T)
    (sample : Training.Paired.Counts r (flexLogs hh S T)) :
    FlexSecure hh S T ↔ Tally.FiniteBalance q
      (direct (q := q) S hh (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T) r) := by

  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let lim := fun i ↦ Actor.tagged_limit (fix T i)
  have fit := (Training.Paired.counts_iff (S.T.positive m q h)).mp sample
  have primitive := flex_reduction (U := single bits pm pq)
    (schedule q) hh S room T ok pm pq ph (PolyBound.const 1) pr pu
    (Grouped.Meter.whole_timely q) (Filtered.VCD.Input.sameTraining bits (fun _ ↦ 1) pm pq)
    hk se active
  have agree := Training.Paired.Adequate.close (K := S.K) (e := S.e) (hh := hh)
    (f := fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (A := flexPlayer T) (cuts q)
    (S.T.positive m q h) (S.law.exact m q h S.independent) lim fit primitive
  have eq := (Joint.perStage_iff (fun z ↦ (cuts q z).positive)
    (PolyBound.const 1) agree).trans
      (direct_iff S hh _ _ r lim (cuts q))
  rw [FlexSecure,flex_eq]
  refine ⟨fun h ↦ eq.mp h.1,fun balanced ↦ ?_⟩
  have ki := eq.mpr balanced
  rw [← flex_eq] at ki ⊢
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨ki,rel,flex_score S hh T ki rel⟩

end Proofs.BeeKEM.Security.Live.Phase.Private.Paired
