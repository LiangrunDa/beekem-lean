module

public import Proofs.BeeKEM.Security.PhasePrivateWindowUpTo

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
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (pL : PolyBound L) (fast : H.Fast)

open Residual (rawTotal flexTotal)
include room ok pm pq ph pr pu pL fast

theorem raw_up
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw H hh S A unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw H hh S A unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw H hh S A unit)))
    (active : RawReady q A) :
    UpTo (fun z k ↦ rawKI S hh (A (clipped q z k)) q z k)
      (magnitude (H.missed hh S (fun _ ↦ Data.unchanged) r (fun a j z _ ↦ rawPlayer q (A a) j z))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have pair := raw_estimate (r := r) (N := fun _ ↦ 1) (B := L) (S := S.S)
    (a := fun j z k ↦ rawTotal m q h hh S.K S.e S.S (rawPlayer q (A (clipped q z k)) j) z k)
    (u := fun j z k ↦ ByKey.averageError (cuts q) (ByKey.lift (H.choices P bits h j))
      hh S.K S.e S.S (fun _ ↦ Data.unchanged) (fun a _ ↦ rawPlayer q (A (clipped q z k)) j a) z k)
    (v := fun j z k ↦ ByKey.averageMiss (cuts q) (ByKey.lift (H.choices P bits h j))
      hh S.K S.e S.S (fun _ ↦ Data.unchanged) (fun a _ ↦ rawPlayer q (A (clipped q z k)) j a) z k)
    (fun _ ↦ Nat.zero_lt_one) (H.rawTests hh S A)
    (fun j z k hk ↦ by
      have lim := Actor.originals_limit q (fix (A (clipped q z k)) j)
      have step := ByKey.raw_estimate (hh := hh) (e := S.e) (cuts q) S.fill S.pad S.consistent
        room S.independent (H.choices P bits h j) lim
        (H.reads P bits h j _) z k hk
      simp only [Phase.Auto.charge] at step ⊢
      rw [H.raw_term hh S A j false z k,H.raw_term hh S A j true z k]
      exact step)
  have est := UpTo.estimate pair pq ph pL
    (H.raw_reduction hh S A ok pm pq ph pr pu pL fast hk se out active)
  exact est.left fun z k _ ↦ le_of_eq
    (congrFun (congrFun (raw_eq S hh (A (clipped q z k)) q) z) k)

theorem raw_bound
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw H hh S A unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw H hh S A unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw H hh S A unit)))
    (active : RawReady q A)
    (low : UniformSmall (magnitude (H.missed hh S (fun _ ↦ Data.unchanged) r (fun a j z _ ↦ rawPlayer q (A a) j z)))) :
    UniformSmall (fun z k ↦ rawKI S hh (A (clipped q z k)) q z k) :=
  (H.raw_up hh S A room ok pm pq ph pr pu pL fast hk se out active).small low

theorem flex_up
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex H hh S T unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex H hh S T unit)))
    (active : FlexReady T) :
    UpTo (fun z k ↦ flexKI S hh (T (clipped q z k)) z k)
      (magnitude (H.missed hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun a ↦ flexPlayer (T a)))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have pair := flex_estimate (r := r) (N := fun _ ↦ 1) (B := L) (S := S.S)
    (a := fun j z k ↦ flexTotal hh S.K S.e S.S (flexPlayer (T (clipped q z k)) j) S.enc S.decode z k)
    (u := fun j z k ↦ ByKey.averageError (cuts q) (ByKey.lift (H.choices P bits h j))
      hh S.K S.e S.S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer (T (clipped q z k)) j) z k)
    (v := fun j z k ↦ ByKey.averageMiss (cuts q) (ByKey.lift (H.choices P bits h j))
      hh S.K S.e S.S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer (T (clipped q z k)) j) z k)
    (fun _ ↦ Nat.zero_lt_one) (H.flexTests hh S T)
    (fun j z k hk ↦ by
      have lim := Actor.tagged_limit (fix (T (clipped q z k)) j)
      have step := ByKey.flex_estimate (hh := hh) (e := S.e) (cuts q) S.fill S.pad S.consistent
        room S.independent (ByKey.lift (H.choices P bits h j)) S.parse S.uniformKey lim
        (H.reads P bits h j _) z k hk
      simp only [Phase.Auto.charge] at step ⊢
      rw [H.flex_term hh S T j false z k,H.flex_term hh S T j true z k]
      exact step)
  have est := UpTo.estimate pair pq ph pL
    (H.flex_reduction hh S T ok pm pq ph pr pu pL fast hk se active)
  exact est.left fun z k _ ↦ le_of_eq
    (congrFun (congrFun (flex_eq S hh (T (clipped q z k))) z) k)

theorem flex_bound
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex H hh S T unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex H hh S T unit)))
    (active : FlexReady T)
    (low : UniformSmall (magnitude (H.missed hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun a ↦ flexPlayer (T a))))) :
    UniformSmall (fun z k ↦ flexKI S hh (T (clipped q z k)) z k) :=
  (H.flex_up hh S T room ok pm pq ph pr pu pL fast hk se active).small low

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
