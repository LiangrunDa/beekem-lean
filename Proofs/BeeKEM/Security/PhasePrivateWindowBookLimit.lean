module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookComplete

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

variable (unit : Nat → Nat)

structure RawInputs : Prop where
  hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw H hh S (Last.plainOnly q A) unit)))
  se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw H hh S (Last.plainOnly q A) unit))
  out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw H hh S (Last.plainOnly q A) unit))

structure FlexInputs : Prop where
  hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex H hh S (Last.tagOnly T) unit)))
  se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex H hh S (Last.tagOnly T) unit))

variable {unit}
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (pL : PolyBound L) (fast : H.Fast)

include room ok pm pq ph pr pu pL fast

theorem raw_limit
    (params : H.RawInputs hh S A unit) (active : RawFast q A) :
    UpTo (rawKI S hh A q) (magnitude
      (Randomize.avg (count r) (H.uncovered hh S (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z)))) := by
  rw [← Last.raw_ki]
  have step := H.raw_up hh S (Last.plainOnly q A) room ok pm pq ph pr pu pL fast
    params.hk params.se params.out (Last.raw_ready A pq active)
  rw [H.fold_last hh S (fun _ ↦ Data.unchanged) r
    (fun a j z _ ↦ rawPlayer q (Last.plainOnly q A a) j z)
    (fun a j z _ ↦ Actor.originals_limit q (fix (Last.plainOnly q A a) j) z)
    (X := (fun j z _ ↦ rawPlayer q A j z))
    (fun a j z ↦ funext fun t ↦ Last.fixed_raw a A q j z)] at step
  exact step

theorem flex_limit
    (params : H.FlexInputs hh S T unit) (active : FlexFast T) :
    UpTo (flexKI S hh T) (magnitude
      (Randomize.avg (count r) (H.uncovered hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T)))) := by
  rw [← Last.flex_ki]
  have step := H.flex_up hh S (Last.tagOnly T) room ok pm pq ph pr pu pL fast
    params.hk params.se (Last.flex_ready T pq active)
  rw [H.fold_last hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
    (fun a ↦ flexPlayer (Last.tagOnly T a))
    (fun a j ↦ Actor.tagged_limit (fix (Last.tagOnly T a) j))
    (X := (flexPlayer T))
    (fun a j z ↦ funext fun t ↦ Last.fixed_flex a T j z t)] at step
  exact step

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
