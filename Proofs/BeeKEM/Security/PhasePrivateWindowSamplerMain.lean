module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerRisk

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

variable {P : Nat → Suite} {bits m q h r s L W : Nat → Nat} {σ : Nat → Type}

open Pack (Feature Online)
open Pack.Meter (Slicer)
open Pack.Keyed.Meter (Routine)
open Prune.Meter (onlineCost)
open Cost (Tick)
open RandomBits (clipped)
open Filtered.Direct (cuts schedule)

namespace Sampler

variable (G : Sampler m q r s L W) (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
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
    (pr : PolyBound r) (pu : PolyBound unit) (pL : PolyBound L) (hd : ∀ z, 0 < d z)
    (pd : PolyBound d) (ps : PolyBound s) (fast : G.Fast)

variable (correct : Negligible S.error)
include room ok pm pq ph pr pu pL hd pd ps fast correct

theorem raw_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (Book.raw (G.plan d hd) hh S (Last.plainOnly q (Extra.expand (budget s d) A)) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (Book.raw (G.plan d hd) hh S (Last.plainOnly q (Extra.expand (budget s d) A)) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (Book.raw (G.plan d hd) hh S (Last.plainOnly q (Extra.expand (budget s d) A)) unit)))
    (active : RawFast q A)
    (test : G.RawOften d hh S A) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have coin := budget_poly d ps pd
  have low := G.mostly d hh S (fun _ ↦ Data.unchanged)
    (fun j z _ ↦ rawPlayer q A j z) (fun j z _ ↦ rawPlayer q (Extra.expand (budget s d) A) j z) hd
    (fun z j v ↦ funext fun _ ↦ Extra.raw_play (budget s d) A q z j v) test
  have secure := (G.plan d hd).raw_guarded hh S (Extra.expand (budget s d) A) room ok pm pq ph
    (pr.add coin) pu ((tries_poly d pd).mul pL)
    (G.book_fast (tries d) (tries_pos d hd) pr ps (tries_poly d pd) fast)
    correct hk se out (Extra.raw_fast (budget s d) A pr coin active) low
  have ki : UniformSmall (rawKI S hh A q) := by
    rw [← Extra.raw_ki (budget s d)]
    exact secure.1
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨ki,rel,raw_score S hh A ki rel⟩

theorem flex_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (Book.flex (G.plan d hd) hh S (Last.tagOnly (Extra.expand (budget s d) T)) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (Book.flex (G.plan d hd) hh S (Last.tagOnly (Extra.expand (budget s d) T)) unit)))
    (active : FlexFast T)
    (test : G.FlexOften d hh S T) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have coin := budget_poly d ps pd
  have low := G.mostly d hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T) (flexPlayer (Extra.expand (budget s d) T)) hd
    (fun z j v ↦ Extra.flex_play (budget s d) T z j v) test
  have secure := (G.plan d hd).flex_guarded hh S (Extra.expand (budget s d) T) room ok pm pq ph
    (pr.add coin) pu ((tries_poly d pd).mul pL)
    (G.book_fast (tries d) (tries_pos d hd) pr ps (tries_poly d pd) fast)
    correct hk se (Extra.flex_fast (budget s d) T pr coin active) low
  have ki : UniformSmall (flexKI S hh T) := by
    rw [← Extra.flex_ki (budget s d)]
    exact secure.1
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨ki,rel,flex_score S hh T ki rel⟩

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
