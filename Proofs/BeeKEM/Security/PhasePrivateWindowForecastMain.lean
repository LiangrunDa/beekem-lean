module

public import Proofs.BeeKEM.Security.PhasePrivateWindowForecastRisk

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

variable {P : Nat → Suite} {bits m q h r s L W N n a : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

open Pack.Labeling (Limits Buckets Site coor)
open Neighborhood (Coord value)
open Joint (limits)
open Peel.Product
open Sampler.Bucket (Layout)

namespace Forecast

variable (C : Models m q r) (a : Nat → Nat) (b : Nat)
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {unit : Nat → Nat}
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit)
    (pa : PolyBound (fun z ↦ 2^(a z))) (ready : Fast C)
    (correct : Negligible S.error)

open Sampler.Bucket (coinCount loss)

def extra (m q a : Nat → Nat) (b : Nat) :=
  Sampler.budget (coinCount (slots m q)) (loss (slots m q) a b)

include room ok pm pq ph pr pu pa ready correct

theorem raw_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (Book.raw ((layout C).rates a b) hh S (Last.plainOnly q (Extra.expand (extra m q a b) A)) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (Book.raw ((layout C).rates a b) hh S (Last.plainOnly q (Extra.expand (extra m q a b) A)) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (Book.raw ((layout C).rates a b) hh S (Last.plainOnly q (Extra.expand (extra m q a b) A)) unit)))
    (active : RawFast q A)
    (test : RawRare C a b hh S A) :
    RawSecure hh S A q :=
  (layout C).raw_main a b hh S A room ok pm pq ph pr pu (slots_poly pm pq) pa
    (fast C ready) correct hk se out active
    (covers C a b hh S (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z) test)

theorem flex_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (Book.flex ((layout C).rates a b) hh S (Last.tagOnly (Extra.expand (extra m q a b) T)) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (Book.flex ((layout C).rates a b) hh S (Last.tagOnly (Extra.expand (extra m q a b) T)) unit)))
    (active : FlexFast T)
    (test : FlexRare C a b hh S T) :
    FlexSecure hh S T :=
  (layout C).flex_main a b hh S T room ok pm pq ph pr pu (slots_poly pm pq) pa
    (fast C ready) correct hk se active
    (covers C a b hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T) test)

end Forecast

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
