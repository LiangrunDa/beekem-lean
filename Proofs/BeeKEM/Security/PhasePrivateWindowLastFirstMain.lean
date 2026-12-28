module

public import Proofs.BeeKEM.Security.PhasePrivateWindowLastFirst
public import Proofs.BeeKEM.Security.PhasePrivateWindowLastContactMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last.Moment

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

def RawBound : Prop :=
  Bound (q := q) hh S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q A j z)

def FlexBound : Prop :=
  Bound hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)

def RawCounts : Prop :=
  Counts (plainOnly q A) (fun a j ↦ plainTrace S hh room (fix (plainOnly q A a) j))
    (S.T.positive m q h)

def FlexCounts : Prop :=
  Counts (tagOnly T) (fun a j ↦ derivedTrace S hh room (fix (tagOnly T a) j))
    (S.T.positive m q h)

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r)

include ok pm pq ph

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK] in
include pr in
theorem short (d : Nat) :
    Lottery.Short (fun z ↦ Fintype.card
      (WidthTest.BatchSeed r bits q (S.T.width m q h) d z)) :=
  WidthTest.short ok.bits pq pr ((S.fast ok).short pm pq ph) d

theorem raw_fast (active : RawFast q A) (d : Nat) :
    WidthTest.Timed (plainOnly q A)
      (fun a j ↦ plainTrace S hh room (fix (plainOnly q A a) j))
      (S.T.positive m q h) d :=
  WidthTest.raw_fast hh S room _ ok pm pq ph (raw_ready A pq active) d

theorem flex_fast (active : FlexFast T) (d : Nat) :
    WidthTest.Timed (tagOnly T) (fun a j ↦ derivedTrace S hh room (fix (tagOnly T a) j))
      (S.T.positive m q h) d :=
  WidthTest.flex_fast hh S room _ ok pm pq ph (flex_ready T pq active) d

omit ok ph pm pq

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_counts_iff : RawCounts hh S room A ↔ RawBound (q := q) hh S A :=
  counts_bound (q := q) hh S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q A j z)
    (fun a j z _ ↦ rawPlayer q (plainOnly q A a) j z)
    (fun a j z ↦ funext fun _ ↦ fixed_raw a A q j z)
    (plainOnly q A) (fun a j ↦ plainTrace S hh room (fix (plainOnly q A a) j))

theorem flex_counts_iff : FlexCounts hh S room T ↔ FlexBound hh S T :=
  counts_bound hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)
    (fun a j ↦ flexPlayer (tagOnly T a) j)
    (fun a j z ↦ funext fun t ↦ fixed_flex a T j z t)
    (tagOnly T) (fun a j ↦ derivedTrace S hh room (fix (tagOnly T a) j))

include pm pq

theorem raw_rare_iff : RawBound (q := q) hh S A ↔ RawRare hh S r q A :=
  bound_rare (q := q) hh S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q A j z)
    (fun a j z _ ↦ rawPlayer q (plainOnly q A a) j z)
    (fun a j z ↦ funext fun _ ↦ fixed_raw a A q j z) pm pq
    (fun a j z _ ↦ Actor.originals_limit q (fix (plainOnly q A a) j) z)

theorem flex_rare_iff : FlexBound hh S T ↔ FlexRare hh S r T :=
  bound_rare hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)
    (fun a j ↦ flexPlayer (tagOnly T a) j)
    (fun a j z ↦ funext fun t ↦ fixed_flex a T j z t) pm pq
    (fun a j ↦ Actor.tagged_limit (fix (tagOnly T a) j))

theorem raw_of_frequent (good : Overlap.RawFrequent (q := q) hh S A) :
    RawBound (q := q) hh S A :=
  (raw_rare_iff hh S A pm pq).mpr (Overlap.raw_rare hh S A pm pq good)

theorem flex_of_frequent (good : Overlap.FlexFrequent hh S T) :
    FlexBound hh S T :=
  (flex_rare_iff hh S T pm pq).mpr (Overlap.flex_rare hh S T pm pq good)

theorem raw_of_counts (good : Overlap.RawFew hh S room A) : RawCounts hh S room A :=
  (raw_counts_iff hh S room A).mpr
    (raw_of_frequent hh S A pm pq ((Overlap.raw_few_iff hh S room A pm pq).mp good))

theorem flex_of_counts (good : Overlap.FlexFew hh S room T) : FlexCounts hh S room T :=
  (flex_counts_iff hh S room T).mpr
    (flex_of_frequent hh S T pm pq ((Overlap.flex_few_iff hh S room T pm pq).mp good))

variable {unit : Nat → Nat} (pu : PolyBound unit) (correct : Negligible S.error)

include ok ph pr pu correct

theorem raw_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (Window.raw hh S room (plainOnly q A) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (Window.raw hh S room (plainOnly q A) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (Window.raw hh S room (plainOnly q A) unit)))
    (active : RawFast q A)
    (test : RawBound (q := q) hh S A) :
    RawSecure hh S A q :=
  Last.raw_main hh S room A ok pm pq ph pr pu correct hk se out active
    ((raw_rare_iff hh S A pm pq).mp test)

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

theorem flex_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (Window.flex hh S room (tagOnly T) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (Window.flex hh S room (tagOnly T) unit)))
    (active : FlexFast T)
    (test : FlexBound hh S T) :
    FlexSecure hh S T :=
  Last.flex_main hh S room T ok pm pq ph pr pu correct hk se active
    ((flex_rare_iff hh S T pm pq).mp test)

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

end Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last.Moment
