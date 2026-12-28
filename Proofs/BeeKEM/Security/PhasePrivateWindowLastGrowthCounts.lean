module

public import Proofs.BeeKEM.Security.PhasePrivateWindowLastGrowthMain
public import Proofs.BeeKEM.Security.PhasePrivateIdealDiagonal
public import Proofs.BeeKEM.Security.PhasePrivateWindowLastFirstMain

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

open Private.Ideal

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

def RawAdequate : Prop :=
  Adequate (q := q) hh S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q A j z)

def FlexAdequate : Prop :=
  Adequate hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)

def RawCounts : Prop :=
  DiagonalTest.Counts (plainOnly q A) (fun a j ↦ plainTrace S hh room (fix (plainOnly q A a) j))
    (S.T.positive m q h)

def FlexCounts : Prop :=
  DiagonalTest.Counts (tagOnly T) (fun a j ↦ derivedTrace S hh room (fix (tagOnly T a) j))
    (S.T.positive m q h)

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r)

include ok pm pq ph

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK] in
include pr in
theorem short (i d : Nat) :
    Lottery.Short (fun z ↦ Fintype.card
      (DiagonalTest.BatchSeed r bits m q (S.T.width m q h) i d z)) :=
  DiagonalTest.short pm ok.bits pq pr ((S.fast ok).short pm pq ph) i d

theorem raw_fast (active : RawFast q A) (i d : Nat) :
    DiagonalTest.Timed (plainOnly q A)
      (fun a j ↦ plainTrace S hh room (fix (plainOnly q A a) j))
      (S.T.positive m q h) i d :=
  DiagonalTest.raw_fast hh S room _ ok pm pq ph (raw_ready A pq active) i d

theorem flex_fast (active : FlexFast T) (i d : Nat) :
    DiagonalTest.Timed (tagOnly T) (fun a j ↦ derivedTrace S hh room (fix (tagOnly T a) j))
      (S.T.positive m q h) i d :=
  DiagonalTest.flex_fast hh S room _ ok pm pq ph (flex_ready T pq active) i d

omit ok ph pm pq

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem counts_adequate
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q)
    (Y : Training.Panel.Players P bits m q)
    (run : ∀ a j z, Y a j z = restrictPlayer a (X j z))
    (D : Nat → DrawCode r σ)
    (V : ∀ a j, Learning.Meter.TraceCode (Training.Meter.records
      (Ordinary.runs hh S.K S.e f (Y a j) (S.T.draws m q h)))) :
    DiagonalTest.Counts D V (S.T.positive m q h) ↔ Adequate hh S f r X := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [adequate_iff hh S f r X Y run]
  exact DiagonalTest.counts_iff hh D V (S.T.positive m q h) (S.law.exact m q h S.independent)

theorem raw_counts_iff : RawCounts hh S room A ↔ RawAdequate (q := q) hh S A :=
  counts_adequate (q := q) hh S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q A j z)
    (fun a j z _ ↦ rawPlayer q (plainOnly q A a) j z)
    (fun a j z ↦ funext fun _ ↦ fixed_raw a A q j z)
    (plainOnly q A) (fun a j ↦ plainTrace S hh room (fix (plainOnly q A a) j))

theorem flex_counts_iff : FlexCounts hh S room T ↔ FlexAdequate hh S T :=
  counts_adequate hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)
    (fun a j ↦ flexPlayer (tagOnly T a) j)
    (fun a j z ↦ funext fun t ↦ fixed_flex a T j z t)
    (tagOnly T) (fun a j ↦ derivedTrace S hh room (fix (tagOnly T a) j))

include pm pq

theorem raw_of_rare (ok : RawRare hh S r q A) : RawCounts hh S room A :=
  (raw_counts_iff hh S room A).mpr
    ((of_bound ((Moment.raw_rare_iff hh S A pm pq).mpr ok)).adequate pm pq)

theorem flex_of_rare (ok : FlexRare hh S r T) : FlexCounts hh S room T :=
  (flex_counts_iff hh S room T).mpr
    ((of_bound ((Moment.flex_rare_iff hh S T pm pq).mpr ok)).adequate pm pq)

variable {unit : Nat → Nat} (pu : PolyBound unit) (correct : Negligible S.error)

include ok ph pr pu correct

theorem raw_counts
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (Window.raw hh S room (plainOnly q A) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (Window.raw hh S room (plainOnly q A) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (Window.raw hh S room (plainOnly q A) unit)))
    (active : RawFast q A)
    (test : RawCounts hh S room A) :
    RawSecure hh S A q :=
  raw_main hh S room A ok pm pq ph pr pu correct hk se out active
    ((raw_counts_iff hh S room A).mp test)

theorem flex_counts
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (Window.flex hh S room (tagOnly T) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (Window.flex hh S room (tagOnly T) unit)))
    (active : FlexFast T)
    (test : FlexCounts hh S room T) :
    FlexSecure hh S T :=
  flex_main hh S room T ok pm pq ph pr pu correct hk se active
    ((flex_counts_iff hh S room T).mp test)

end Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last.Growth
