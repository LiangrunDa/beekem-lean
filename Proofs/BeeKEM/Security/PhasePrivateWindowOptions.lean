module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerLimit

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

structure Options (m q r : Nat → Nat) where
  s : Nat → Nat
  L : Nat → Nat
  W : Nat → Nat
  d : Nat → Nat
  unit : Nat → Nat
  G : Sampler m q r s L W
  hd : ∀ z, 0 < d z
  pd : PolyBound d
  ps : PolyBound s
  pu : PolyBound unit
  pL : PolyBound L
  fast : G.Fast

namespace Options

open Sampler (tries tries_pos tries_poly budget_poly)

variable (B : Options m q r) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def Raw := (B.G.plan B.d B.hd).RawInputs hh S (Extra.expand (Sampler.budget B.s B.d) A) B.unit

def Flex := (B.G.plan B.d B.hd).FlexInputs hh S (Extra.expand (Sampler.budget B.s B.d) T) B.unit

noncomputable def rawRisk : Amount :=
  B.G.lack B.d hh S (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z)

noncomputable def flexRisk : Amount :=
  B.G.lack B.d hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T)

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pr : PolyBound r)

include room ok pm pq ph pr

theorem raw_up (params : B.Raw hh S A) (active : RawFast q A) :
    UpTo (rawKI S hh A q) (magnitude (B.rawRisk hh S A)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have coin := budget_poly B.d B.ps B.pd
  have gap := B.G.up B.d hh S (fun _ ↦ Data.unchanged)
    (fun j z _ ↦ rawPlayer q A j z) (fun j z _ ↦ rawPlayer q (Extra.expand (Sampler.budget B.s B.d) A) j z) B.hd
    (fun z j v ↦ funext fun _ ↦ Extra.raw_play (Sampler.budget B.s B.d) A q z j v)
  have tested := (B.G.plan B.d B.hd).raw_limit hh S (Extra.expand (Sampler.budget B.s B.d) A)
    room ok pm pq ph (pr.add coin) B.pu ((tries_poly B.d B.pd).mul B.pL)
    (B.G.book_fast (tries B.d) (tries_pos B.d B.hd) pr B.ps (tries_poly B.d B.pd) B.fast)
    params (Extra.raw_fast (Sampler.budget B.s B.d) A pr coin active)
  rw [← Extra.raw_ki (Sampler.budget B.s B.d)]
  exact tested.trans gap

theorem flex_up (params : B.Flex hh S T) (active : FlexFast T) :
    UpTo (flexKI S hh T) (magnitude (B.flexRisk hh S T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have coin := budget_poly B.d B.ps B.pd
  have gap := B.G.up B.d hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T) (flexPlayer (Extra.expand (Sampler.budget B.s B.d) T)) B.hd
    (fun z j v ↦ Extra.flex_play (Sampler.budget B.s B.d) T z j v)
  have tested := (B.G.plan B.d B.hd).flex_limit hh S (Extra.expand (Sampler.budget B.s B.d) T)
    room ok pm pq ph (pr.add coin) B.pu ((tries_poly B.d B.pd).mul B.pL)
    (B.G.book_fast (tries B.d) (tries_pos B.d B.hd) pr B.ps (tries_poly B.d B.pd) B.fast)
    params (Extra.flex_fast (Sampler.budget B.s B.d) T pr coin active)
  rw [← Extra.flex_ki (Sampler.budget B.s B.d)]
  exact tested.trans gap

end Options

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
