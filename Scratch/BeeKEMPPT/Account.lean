module

public import Proofs.BeeKEM.PPT.Core

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret SingleChallenge
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window Oracle
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.Direct (cuts)
open Oracle.RandomBits (clipped)
open Phase.Private.Binary (rawClass flexClass)

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {σ : Nat → Type}
variable {L W : Nat → Nat}
variable (H : Book m q L W) (hh : ∀ z, 0 < h z) (S : Setup P bits) {r : Nat → Nat}
    (A : Nat → Phase.Private.Original P bits m σ r) (T : Nat → Phase.Private.Tagged P bits m q σ r)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {unit : Nat → Nat}
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pr : PolyBound r) (pu : PolyBound unit) (pL : PolyBound L) (fast : H.Fast)

include room ok pm pq ph pr pu pL fast

theorem raw_close (hk : RandomBits.Unary.HKR S.S S.T q
      (RandomBits.Original.sharedClass S.T (rawClass H hh S A unit)))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (rawClass H hh S A unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (rawClass H hh S A unit)))
    (active : RawReady q A) :
    Residual.Close (fun z k ↦ totalRaw m q h hh S (A (clipped q z k)) z k)
      (H.residual hh S (fun _ ↦ Data.unchanged) r (fun a j z _ ↦ rawPlayer q (A a) j z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable : RandomBits.Original.Directory (rawClass H hh S A unit) (clipped q) :=
    fun _ ↦ H.raw_directory hh S A unit false
  have entry := RandomBits.Original.at_entry (F := rawClass H hh S A unit) S.independent
    (hk.full pq (S.fast ok) S.law (stable.keys_stabilize S.S))
    (se.full pq (S.fast ok) S.law (stable.ciphers_stabilize S.S))
    (out.full pq (S.fast ok) S.law ok.bits (stable.outputs_stabilize S.S S.e))
    () (S.fast ok) S.law ok.bits pm pq
  obtain ⟨G, fit⟩ := raw_permits (D := H.rawBranch hh S A false)
    (menu q A) pr (menu_fast pq active.1) pm pq ph
    (Phase.Meter.width_short ok.bits pq (PolyBound.const 1).clog_two pL.clog_two)
    pu (H.rawCode hh S A false) (H.raw_inner hh S A false ok pm pq ph pL fast active) entry
  have eq : Phase.Randomize.raw (count r) (H.rawBranch hh S A false) false =
      Phase.Randomize.raw (count r) (H.rawTests hh S A) false := by
    unfold Phase.Randomize.raw Book.rawBranch
    rfl
  rw [eq] at fit
  have shape : Phase.Randomize.Aligned (H.rawTests hh S A) S.e := by
    intro j c z k l x
    exact Phase.ByKey.raw_shape (cuts q) (H.choices P bits h j) hh S.e S.fill S.pad
      (rawPlayer q (A (clipped q z k)) j) c z k l x
  have small := Phase.Randomize.raw_small (w := count r) (D := H.rawTests hh S A)
    S.consistent pm pq ph G shape false fit
  exact Common.scale pq ph pL small (H.raw_account hh S A room)

theorem flex_close (hk : RandomBits.Unary.HKR S.S S.T q
      (RandomBits.Tagged.sharedClass S.T (flexClass H hh S T unit)))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flexClass H hh S T unit)))
    (active : FlexReady T) :
    Residual.Close (fun z k ↦ totalFlex hh S (T (clipped q z k)) z k)
      (H.residual hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
        (fun a ↦ flexPlayer (T a))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable : RandomBits.Tagged.Directory (flexClass H hh S T unit) (clipped q) :=
    fun _ ↦ H.flex_directory hh S T unit false
  have entry := RandomBits.Tagged.at_entry (F := flexClass H hh S T unit) S.independent S.uniformKey
    (hk.full pq (S.fast ok) S.law (stable.keys_stabilize S.S))
    (se.full pq (S.fast ok) S.law (stable.ciphers_stabilize S.S))
    () (S.fast ok) S.law ok.bits pm pq
  obtain ⟨G, fit⟩ := flex_permits (D := H.flexBranch hh S T false)
    (menu q T) pr (menu_fast pq active.1) pm pq ph
    (Phase.Meter.width_short ok.bits pq (PolyBound.const 1).clog_two pL.clog_two)
    pu (H.flexCode hh S T false) (H.flex_inner hh S T false ok pm pq ph pL fast active) entry
  have eq : Phase.Randomize.flex (count r) (H.flexBranch hh S T false) false =
      Phase.Randomize.flex (count r) (H.flexTests hh S T) false := by
    unfold Phase.Randomize.flex Book.flexBranch
    rfl
  rw [eq] at fit
  have small := Phase.Randomize.flex_small (w := count r) (D := H.flexTests hh S T)
    S.consistent pm pq ph G false fit
  exact Common.scale pq ph pL small (H.flex_account hh S T room)

end Proofs.BeeKEM.Security.PPT
