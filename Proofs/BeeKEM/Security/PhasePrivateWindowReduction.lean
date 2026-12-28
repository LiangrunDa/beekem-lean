module

public import Proofs.BeeKEM.Security.PhasePrivateWindowFee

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

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)

open Residual (magnitude)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {unit : Nat → Nat}
    (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit)

include ok pm pq ph pr pu

theorem raw_reduction
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw hh S room A unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw hh S room A unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw hh S room A unit)))
    (active : RawReady q A) (i d : Nat) (b : Bool) :
    UniformSmall (magnitude (Randomize.rawTerm
      (Randomize.raw (count r) (rawTests (q := q) hh S i d A)) S.S b)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable := raw_directory hh S room A unit
  have key := hk.full pq (S.fast ok) S.law (RandomBits.Unary.add_checker (stable.keys_stabilize S.S))
  have enc := se.full pq (S.fast ok) S.law (stable.ciphers_stabilize S.S)
  have pub := out.full pq (S.fast ok) S.law ok.bits (stable.outputs_stabilize S.S S.e)
  have entry := RandomBits.Original.at_entry S.independent (Average.Honest.core key)
    enc pub (i,d,b) (S.fast ok) S.law ok.bits pm pq
  have inner := raw_inner hh S room i d A b ok pm pq ph active
  obtain ⟨G,fit⟩ := raw_permits (D := rawBranch hh S i d A b)
    (menu q A) pr (menu_fast pq active.1) pm pq ph (Private.Ideal.span_short S i d ok pm pq ph) pu
    (rawCode hh S room i d A b) inner entry
  have eq : Randomize.raw (count r) (rawBranch (q := q) hh S i d A b) false =
      Randomize.raw (count r) (rawTests hh S i d A) b := by
    unfold Randomize.raw rawBranch
    rfl
  rw [eq] at fit
  have alg : Randomize.Aligned (rawTests (q := q) hh S i d A) S.e := by
    intro j c z k l x
    let actor := A (RandomBits.clipped q z k)
    let U := Private.Ideal.plan (q := q) hh S i d (fun _ ↦ Data.unchanged)
      (fun t _ ↦ rawPlayer q actor j t)
    let D := fun s ↦ ByKey.Audit.rawTests (Filtered.Direct.cuts q) (fun _ _ _ ↦ true)
      (U s) hh S.e S.fill S.pad (rawPlayer q actor j)
    exact Randomize.shape (D := D) (fun s ↦
      ByKey.Audit.raw_shape (Filtered.Direct.cuts q) _ (U s) hh S.e S.fill S.pad (rawPlayer q actor j)) c z k l x
  exact Randomize.raw_small (D := rawTests hh S i d A) S.consistent pm pq ph G alg b fit

theorem flex_reduction
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex hh S room T unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex hh S room T unit)))
    (active : FlexReady T) (i d : Nat) (b : Bool) :
    UniformSmall (magnitude (Randomize.flexTerm
      (Randomize.flex (count r) (flexTests hh S i d T)) S.S b)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable := flex_directory hh S room T unit
  have key := hk.full pq (S.fast ok) S.law (RandomBits.Unary.add_checker (stable.keys_stabilize S.S))
  have enc := se.full pq (S.fast ok) S.law (stable.ciphers_stabilize S.S)
  have entry := RandomBits.Tagged.at_entry S.independent S.uniformKey (Average.Honest.core key)
    enc (i,d,b) (S.fast ok) S.law ok.bits pm pq
  have inner := flex_inner hh S room i d T b ok pm pq ph active
  obtain ⟨G,fit⟩ := flex_permits (D := flexBranch hh S i d T b)
    (menu q T) pr (menu_fast pq active.1) pm pq ph (Private.Ideal.span_short S i d ok pm pq ph) pu
    (flexCode hh S room i d T b) inner entry
  have eq : Randomize.flex (count r) (flexBranch hh S i d T b) false =
      Randomize.flex (count r) (flexTests hh S i d T) b := by
    unfold Randomize.flex flexBranch
    rfl
  rw [eq] at fit
  exact Randomize.flex_small (D := flexTests hh S i d T) S.consistent pm pq ph G b fit

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
