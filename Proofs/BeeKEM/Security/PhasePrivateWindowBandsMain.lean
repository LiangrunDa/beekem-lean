module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBands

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

namespace Bands

variable (d : Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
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
    (pr : PolyBound r) (pu : PolyBound unit)

variable (correct : Negligible S.error)
include room ok pm pq ph pr pu correct

theorem raw_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (Book.raw (plan m q d) hh S (Last.plainOnly q A) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (Book.raw (plan m q d) hh S (Last.plainOnly q A) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (Book.raw (plan m q d) hh S (Last.plainOnly q A) unit)))
    (active : RawFast q A)
    (test : RawRare (q := q) d hh S r A) :
    RawSecure hh S A q :=
  (plan m q d).raw_main hh S A room ok pm pq ph pr pu
    (Traffic.Bands.Mirror.total_poly pm pq d)
    (Book.fixed_fast (Traffic.ScanRows.Intervals.fast d pq)) correct hk se out active
    ((rare_iff (q := q) d hh S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q A j z)).mp test)

theorem flex_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (Book.flex (plan m q d) hh S (Last.tagOnly T) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (Book.flex (plan m q d) hh S (Last.tagOnly T) unit)))
    (active : FlexFast T)
    (test : FlexRare d hh S r T) :
    FlexSecure hh S T :=
  (plan m q d).flex_main hh S T room ok pm pq ph pr pu
    (Traffic.Bands.Mirror.total_poly pm pq d)
    (Book.fixed_fast (Traffic.ScanRows.Intervals.fast d pq)) correct hk se active
    ((rare_iff (q := q) d hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)).mp test)

end Bands

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
