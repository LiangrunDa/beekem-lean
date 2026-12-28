module

public import Proofs.BeeKEM.Security.PhasePrivateIdealAt

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Ideal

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
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Residual (magnitude)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {unit : Nat → Nat}
    (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit)

open Phase.Auto (BoundAt)
open Filtered.Direct (cuts)
variable (correct : Negligible S.error)

def rawRows (q : Nat → Nat) (j : Nat) :=
  Ordinary.table (q := q) S hh (fun _ ↦ Data.unchanged) (fun z _ ↦ rawPlayer q A j z)

def flexRows (j : Nat) :=
  Ordinary.table S hh (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T j)

include ok pm pq ph pr pu correct

theorem raw_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw hh S room A unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw hh S room A unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw hh S room A unit)))
    (active : RawFast q A)
    (test : Training.Mixed r m q (rawRows hh S A q)) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have lim : ∀ j z (_ : Wide.Slot (q z) → (P z).PK), Game.QueryBound (rawPlayer q A j z) (q z+1) :=
    fun j z _ ↦ Actor.originals_limit q (fix A j) z
  obtain ⟨i,acc⟩ := Training.Mixed.accuracy (A := fun j ↦ (fun z _ ↦ rawPlayer q A j z))
    (hh := hh) (K := S.K) (e := S.e) (f := (fun _ ↦ Data.unchanged))
    (cuts q) lim (S.T.positive m q h) (S.law.exact m q h S.independent) pm pq test
  have ki : UniformSmall (rawKI S hh A q) := by
    rw [raw_eq]
    exact BoundAt.small (N := fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one) (PolyBound.const 1)
      fun d ↦ raw_at hh S room A pm pq ph i d (acc d)
        (raw_reduction hh S room A ok pm pq ph pr pu hk se out active i d)
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨ki,rel,raw_score S hh A ki rel⟩

theorem flex_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex hh S room T unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex hh S room T unit)))
    (active : FlexFast T)
    (test : Training.Mixed r m q (flexRows hh S T)) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have lim : ∀ j z t, Game.QueryBound ((flexPlayer T j) z t) (q z+1) :=
    fun j ↦ Actor.tagged_limit (fix T j)
  obtain ⟨i,acc⟩ := Training.Mixed.accuracy (A := fun j ↦ (flexPlayer T j))
    (hh := hh) (K := S.K) (e := S.e) (f := (fun z ↦ Derived.transform (S.enc z) (S.decode z)))
    (cuts q) lim (S.T.positive m q h) (S.law.exact m q h S.independent) pm pq test
  have ki : UniformSmall (flexKI S hh T) := by
    rw [flex_eq]
    exact BoundAt.small (N := fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one) (PolyBound.const 1)
      fun d ↦ flex_at hh S room T pm pq ph i d (acc d)
        (flex_reduction hh S room T ok pm pq ph pr pu hk se active i d)
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨ki,rel,flex_score S hh T ki rel⟩

end Proofs.BeeKEM.Security.Live.Phase.Private.Ideal
