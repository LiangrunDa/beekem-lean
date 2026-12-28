module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookCost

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
    (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)

open Residual (magnitude Amount)
open Phase.Auto (BoundAt Estimate)
open scoped ENNReal

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {unit : Nat → Nat}
    (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (pL : PolyBound L) (fast : H.Fast)

include ok pm pq ph pr pu pL fast

theorem raw_reduction
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw H hh S A unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw H hh S A unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw H hh S A unit)))
    (active : RawReady q A) (b : Bool) :
    UniformSmall (magnitude (Randomize.rawTerm
      (Randomize.raw (count r) (rawTests (q := q) H hh S A)) S.S b)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable := raw_directory H hh S A unit
  have key := hk.full pq (S.fast ok) S.law (RandomBits.Unary.add_checker (stable.keys_stabilize S.S))
  have enc := se.full pq (S.fast ok) S.law (stable.ciphers_stabilize S.S)
  have pub := out.full pq (S.fast ok) S.law ok.bits (stable.outputs_stabilize S.S S.e)
  have entry := RandomBits.Original.at_entry S.independent (Average.Honest.core key)
    enc pub b (S.fast ok) S.law ok.bits pm pq
  have inner := raw_inner H hh S A b ok pm pq ph pL fast active
  obtain ⟨G,fit⟩ := raw_permits (D := rawBranch H hh S A b)
    (menu q A) pr (menu_fast pq active.1) pm pq ph (Phase.Meter.width_short ok.bits pq (PolyBound.const 1).clog_two pL.clog_two) pu
    (rawCode H hh S A b) inner entry
  have eq : Randomize.raw (count r) (rawBranch (q := q) H hh S A b) false =
      Randomize.raw (count r) (rawTests H hh S A) b := by
    unfold Randomize.raw rawBranch
    rfl
  rw [eq] at fit
  have alg : Randomize.Aligned (rawTests (q := q) H hh S A) S.e := by
    intro j c z k l x
    let actor := A (RandomBits.clipped q z k)
    exact ByKey.raw_shape (cuts q) (H.choices P bits h j) hh S.e S.fill S.pad
      (rawPlayer q actor j) c z k l x
  exact Randomize.raw_small (D := rawTests H hh S A) S.consistent pm pq ph G alg b fit

theorem flex_reduction
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex H hh S T unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex H hh S T unit)))
    (active : FlexReady T) (b : Bool) :
    UniformSmall (magnitude (Randomize.flexTerm
      (Randomize.flex (count r) (flexTests H hh S T)) S.S b)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable := flex_directory H hh S T unit
  have key := hk.full pq (S.fast ok) S.law (RandomBits.Unary.add_checker (stable.keys_stabilize S.S))
  have enc := se.full pq (S.fast ok) S.law (stable.ciphers_stabilize S.S)
  have entry := RandomBits.Tagged.at_entry S.independent S.uniformKey (Average.Honest.core key)
    enc b (S.fast ok) S.law ok.bits pm pq
  have inner := flex_inner H hh S T b ok pm pq ph pL fast active
  obtain ⟨G,fit⟩ := flex_permits (D := flexBranch H hh S T b)
    (menu q T) pr (menu_fast pq active.1) pm pq ph (Phase.Meter.width_short ok.bits pq (PolyBound.const 1).clog_two pL.clog_two) pu
    (flexCode H hh S T b) inner entry
  have eq : Randomize.flex (count r) (flexBranch H hh S T b) false =
      Randomize.flex (count r) (flexTests H hh S T) b := by
    unfold Randomize.flex flexBranch
    rfl
  rw [eq] at fit
  exact Randomize.flex_small (D := flexTests H hh S T) S.consistent pm pq ph G b fit

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
