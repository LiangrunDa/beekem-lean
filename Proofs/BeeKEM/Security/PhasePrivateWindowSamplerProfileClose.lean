module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileNumeric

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

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler.Profile

open Sampler (tries tries_pos tries_poly budget_poly)

variable (B : Options m q r) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

structure RawInputs : Prop where
  hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (Book.raw (B.G.plan B.d B.hd) hh S
        (fun _ ↦ Extra.expand (budget B.s B.d) A) B.unit)))
  se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (Book.raw (B.G.plan B.d B.hd) hh S
        (fun _ ↦ Extra.expand (budget B.s B.d) A) B.unit))
  out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (Book.raw (B.G.plan B.d B.hd) hh S
        (fun _ ↦ Extra.expand (budget B.s B.d) A) B.unit))

structure FlexInputs : Prop where
  hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (Book.flex (B.G.plan B.d B.hd) hh S
        (fun _ ↦ Extra.expand (budget B.s B.d) T) B.unit)))
  se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (Book.flex (B.G.plan B.d B.hd) hh S
        (fun _ ↦ Extra.expand (budget B.s B.d) T) B.unit))

theorem close_up {p u : Amount} (small : Residual.Close p u) :
    UpTo (magnitude p) (magnitude u) := by
  refine ⟨_, small,fun z k _ ↦ ?_⟩
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [add_sub_cancel,add_comm (u z k),sub_add_cancel] using
    abs_add_le (u z k) (p z k - u z k)

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pr : PolyBound r)

include room ok pm pq ph pr

theorem raw_close (params : RawInputs B hh S A) (active : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A)
      (remainder B.G B.d hh S (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z)) := by
  have coin := budget_poly B.d B.ps B.pd
  have eq := equation B.G B.d hh S (fun _ ↦ Data.unchanged)
    (fun j z _ ↦ rawPlayer q A j z) (fun j z _ ↦ rawPlayer q (Extra.expand (budget B.s B.d) A) j z)
    B.hd (fun j z _ ↦ Actor.originals_limit q (fix A j) z)
    (fun z j v ↦ funext fun _ ↦ Extra.raw_play (budget B.s B.d) A q z j v)
  rw [← eq,← Extra.raw_total (budget B.s B.d)]
  exact (B.G.plan B.d B.hd).raw_close hh S (Extra.expand (budget B.s B.d) A)
    room ok pm pq ph (pr.add coin) B.pu ((tries_poly B.d B.pd).mul B.pL)
    (B.G.book_fast (tries B.d) (tries_pos B.d B.hd) pr B.ps (tries_poly B.d B.pd) B.fast)
    params.hk params.se params.out (Extra.raw_fast (budget B.s B.d) A pr coin active)

theorem flex_close (params : FlexInputs B hh S T) (active : FlexFast T) :
    Residual.Close (totalFlex hh S T)
      (remainder B.G B.d hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T)) := by
  have coin := budget_poly B.d B.ps B.pd
  have eq := equation B.G B.d hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T) (flexPlayer (Extra.expand (budget B.s B.d) T)) B.hd
    (fun j ↦ Actor.tagged_limit (fix T j))
    (fun z j v ↦ Extra.flex_play (budget B.s B.d) T z j v)
  rw [← eq,← Extra.flex_total (budget B.s B.d)]
  exact (B.G.plan B.d B.hd).flex_close hh S (Extra.expand (budget B.s B.d) T)
    room ok pm pq ph (pr.add coin) B.pu ((tries_poly B.d B.pd).mul B.pL)
    (B.G.book_fast (tries B.d) (tries_pos B.d B.hd) pr B.ps (tries_poly B.d B.pd) B.fast)
    params.hk params.se (Extra.flex_fast (budget B.s B.d) T pr coin active)

end Sampler.Profile

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
