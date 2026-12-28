module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryGap
public import Proofs.BeeKEM.Security.PhasePrivateWindowBookIff

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open scoped ENNReal
open Residual (Amount Lower deficit magnitude)
open Window (UpTo Book RawReady FlexReady)
open Lottery.Retry (mean mean_const)
variable {L W s : Nat → Nat}

variable (H : Book m q L W) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (Y : Training.Panel.Players P bits m q)
    (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def omission (j : Nat) : Amount :=
  Cap.amount q fun z a ↦
    (law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real {ω |
      let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω false
      Game.Accept a true t ∧ ¬ H.Pass j z a t}

theorem one_side (z k : Nat) :
    -H.residual hh S f r Y z k ≤ Randomize.avg (count r) (omission H hh S f Y) z k := by
  have neg (u : Nat) (g : Fin u → ℝ) : -mean g = mean fun i ↦ -g i := by
    simp only [mean,Finset.sum_neg_distrib,neg_div]
  unfold Window.Book.residual Randomize.avg
  rw [neg]
  apply Common.Sample.mean_le
  intro i
  simp only [Window.Book.lost,Cap.amount,diff,neg_sub]
  exact sub_le_self _ measureReal_nonneg

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {r}

def rawClass (unit : Nat → Nat) (_ : Unit) := H.raw hh S A unit false

def flexClass (unit : Nat → Nat) (_ : Unit) := H.flex hh S T unit false

structure RawInputs (unit : Nat → Nat) : Prop where
  hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (rawClass H hh S A unit)))
  se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (rawClass H hh S A unit))
  out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (rawClass H hh S A unit))

structure FlexInputs (unit : Nat → Nat) : Prop where
  hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flexClass H hh S T unit)))
  se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flexClass H hh S T unit))

variable {unit : Nat → Nat}
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pr : PolyBound r) (pu : PolyBound unit) (pL : PolyBound L) (fast : H.Fast)

include ok pm pq ph pr pu pL fast

open Window (menu menu_fast)
open Filtered.Direct (cuts)

theorem raw_test (params : RawInputs H hh S A unit) (active : RawReady q A) :
    UniformSmall (magnitude (Randomize.rawTerm
      (Randomize.raw (count r) (H.rawTests hh S A)) S.S false)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable : RandomBits.Original.Directory (rawClass H hh S A unit) (clipped q) :=
    fun _ ↦ H.raw_directory hh S A unit false
  have key := params.hk.full pq (S.fast ok) S.law
    (RandomBits.Unary.add_checker (stable.keys_stabilize S.S))
  have enc := params.se.full pq (S.fast ok) S.law (stable.ciphers_stabilize S.S)
  have pub := params.out.full pq (S.fast ok) S.law ok.bits (stable.outputs_stabilize S.S S.e)
  have entry := RandomBits.Original.at_entry S.independent (Average.Honest.core key)
    enc pub () (S.fast ok) S.law ok.bits pm pq
  have inner := H.raw_inner hh S A false ok pm pq ph pL fast active
  obtain ⟨G,fit⟩ := raw_permits (D := H.rawBranch hh S A false)
    (menu q A) pr (menu_fast pq active.1) pm pq ph
    (Phase.Meter.width_short ok.bits pq (PolyBound.const 1).clog_two pL.clog_two)
    pu (H.rawCode hh S A false) inner entry
  have eq : Randomize.raw (count r) (H.rawBranch hh S A false) false =
      Randomize.raw (count r) (H.rawTests hh S A) false := by
    unfold Randomize.raw Window.Book.rawBranch
    rfl
  rw [eq] at fit
  have shape : Randomize.Aligned (H.rawTests hh S A) S.e := by
    intro j c z k l x
    exact ByKey.raw_shape (cuts q) (H.choices P bits h j) hh S.e S.fill S.pad
      (rawPlayer q (A (clipped q z k)) j) c z k l x
  exact Randomize.raw_small (D := H.rawTests hh S A) S.consistent pm pq ph G shape false fit

theorem flex_test (params : FlexInputs H hh S T unit) (active : FlexReady T) :
    UniformSmall (magnitude (Randomize.flexTerm
      (Randomize.flex (count r) (H.flexTests hh S T)) S.S false)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable : RandomBits.Tagged.Directory (flexClass H hh S T unit) (clipped q) :=
    fun _ ↦ H.flex_directory hh S T unit false
  have key := params.hk.full pq (S.fast ok) S.law
    (RandomBits.Unary.add_checker (stable.keys_stabilize S.S))
  have enc := params.se.full pq (S.fast ok) S.law (stable.ciphers_stabilize S.S)
  have entry := RandomBits.Tagged.at_entry S.independent S.uniformKey (Average.Honest.core key)
    enc () (S.fast ok) S.law ok.bits pm pq
  have inner := H.flex_inner hh S T false ok pm pq ph pL fast active
  obtain ⟨G,fit⟩ := flex_permits (D := H.flexBranch hh S T false)
    (menu q T) pr (menu_fast pq active.1) pm pq ph
    (Phase.Meter.width_short ok.bits pq (PolyBound.const 1).clog_two pL.clog_two)
    pu (H.flexCode hh S T false) inner entry
  have eq : Randomize.flex (count r) (H.flexBranch hh S T false) false =
      Randomize.flex (count r) (H.flexTests hh S T) false := by
    unfold Randomize.flex Window.Book.flexBranch
    rfl
  rw [eq] at fit
  exact Randomize.flex_small (D := H.flexTests hh S T) S.consistent pm pq ph G false fit

include room

theorem raw_close (params : RawInputs H hh S A unit) (active : RawReady q A) :
    Residual.Close (fun z k ↦ totalRaw m q h hh S (A (clipped q z k)) z k)
      (H.residual hh S (fun _ ↦ Data.unchanged) r (fun a j z _ ↦ rawPlayer q (A a) j z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact Common.scale pq ph pL
    (raw_test H hh S A ok pm pq ph pr pu pL fast params active)
    (H.raw_account hh S A room)

theorem flex_close (params : FlexInputs H hh S T unit) (active : FlexReady T) :
    Residual.Close (fun z k ↦ totalFlex hh S (T (clipped q z k)) z k)
      (H.residual hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
        (fun a ↦ flexPlayer (T a))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact Common.scale pq ph pL
    (flex_test H hh S T ok pm pq ph pr pu pL fast params active)
    (H.flex_account hh S T room)

theorem raw_side (params : RawInputs H hh S A unit) (active : RawReady q A) :
    UpTo (deficit (fun z k ↦ totalRaw m q h hh S (A (clipped q z k)) z k))
      (magnitude (Randomize.avg (count r)
        (omission H hh S (fun _ ↦ Data.unchanged) (fun a j z _ ↦ rawPlayer q (A a) j z)))) :=
  (raw_close H hh S A room ok pm pq ph pr pu pL fast params active).upTo
    (fun z k _ ↦ (one_side H hh S _ r _ z k).trans (le_abs_self _))

theorem flex_side (params : FlexInputs H hh S T unit) (active : FlexReady T) :
    UpTo (deficit (fun z k ↦ totalFlex hh S (T (clipped q z k)) z k))
      (magnitude (Randomize.avg (count r)
        (omission H hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
          (fun a ↦ flexPlayer (T a))))) :=
  (flex_close H hh S T room ok pm pq ph pr pu pL fast params active).upTo
    (fun z k _ ↦ (one_side H hh S _ r _ z k).trans (le_abs_self _))

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary
