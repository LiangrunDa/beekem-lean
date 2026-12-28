module

public import Proofs.BeeKEM.Security.PhasePrivateWindowAt
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelWindow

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

open RandomBits (clipped)
open Phase.Auto (BoundAt)
open Filtered.Direct (cuts)

include ok pm pq ph pr pu

theorem raw_secure
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw hh S room A unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw hh S room A unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw hh S room A unit)))
    (active : RawReady q A)
    (test : Training.Panel.RareWindow (q := q) hh S.K S.e S.S (fun _ ↦ Data.unchanged)
      r (fun a j z _ ↦ rawPlayer q (A a) j z)) :
    UniformSmall (fun z k ↦ rawKI S hh (A (clipped q z k)) q z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have lim : ∀ a j z (t : Wide.Slot (q z) → (P z).PK),
      Game.QueryBound (rawPlayer q (A a) j z) (q z+1) :=
    fun a j z _ ↦ Actor.originals_limit q (fix (A a) j) z
  have src := S.law.exact m q h S.independent
  have pw := S.T.positive m q h
  have train := (Training.Panel.rareWindow_iff (A := (fun a j z _ ↦ rawPlayer q (A a) j z))
    src pw pm pq (fun z k _ _ j ↦ lim k j.val z)).mp test
  obtain ⟨i,acc⟩ := Training.Mixed.window (A := (fun a j z _ ↦ rawPlayer q (A a) j z))
    (hh := hh) (K := S.K) (e := S.e) (f := (fun _ ↦ Data.unchanged)) (cuts q) lim pw src pm pq train
  have tiny := BoundAt.small (N := fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one) (PolyBound.const 1)
    fun d ↦ raw_at hh S room A pm pq ph i d (acc d)
      (raw_reduction hh S room A ok pm pq ph pr pu hk se out active i d)
  exact tiny.mono fun z k _ ↦ le_of_eq (congrFun (congrFun (raw_eq S hh (A (clipped q z k)) q) z) k)

theorem flex_secure
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex hh S room T unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex hh S room T unit)))
    (active : FlexReady T)
    (test : Training.Panel.RareWindow (q := q) hh S.K S.e S.S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
      r (fun a j ↦ flexPlayer (T a) j)) :
    UniformSmall (fun z k ↦ flexKI S hh (T (clipped q z k)) z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have lim : ∀ a j z (t : Wide.Slot (q z) → (P z).PK),
      Game.QueryBound (flexPlayer (T a) j z t) (q z+1) :=
    fun a j ↦ Actor.tagged_limit (fix (T a) j)
  have src := S.law.exact m q h S.independent
  have pw := S.T.positive m q h
  have train := (Training.Panel.rareWindow_iff (A := (fun a j ↦ flexPlayer (T a) j))
    src pw pm pq (fun z k _ _ j ↦ lim k j.val z)).mp test
  obtain ⟨i,acc⟩ := Training.Mixed.window (A := (fun a j ↦ flexPlayer (T a) j))
    (hh := hh) (K := S.K) (e := S.e) (f := (fun z ↦ Derived.transform (S.enc z) (S.decode z))) (cuts q) lim pw src pm pq train
  have tiny := BoundAt.small (N := fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one) (PolyBound.const 1)
    fun d ↦ flex_at hh S room T pm pq ph i d (acc d)
      (flex_reduction hh S room T ok pm pq ph pr pu hk se active i d)
  exact tiny.mono fun z k _ ↦ le_of_eq (congrFun (congrFun (flex_eq S hh (T (clipped q z k))) z) k)

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
