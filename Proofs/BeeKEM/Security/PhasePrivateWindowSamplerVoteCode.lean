module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerVoteRisk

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

namespace Sampler.Vote

open Sampler (tries tries_pos tries_poly budget_poly)

variable (B : Options m q r) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Bool)

def Raw : Prop :=
  Binary.RawInputs (B.G.plan B.d B.hd) hh S
    (fun k ↦ Extra.expand (budget B.s B.d) (Binary.raw b q A k)) B.unit

def Flex : Prop :=
  Binary.FlexInputs (B.G.plan B.d B.hd) hh S
    (fun k ↦ Extra.expand (budget B.s B.d) (Binary.flex b T k)) B.unit

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pr : PolyBound r)

include room ok pm pq ph pr

theorem raw_up (params : Raw B hh S A b) (active : RawFast q A) :
    UpTo (Residual.deficit (Binary.rawAmount S hh b A q))
      (magnitude (Counting.fraction (q := q) hh S (fun _ ↦ Data.unchanged)
        (fun j z _ ↦ rawPlayer q A j z) (bad B.G B.d b))) := by
  have step := Binary.raw_extra (budget B.s B.d) (B.G.plan B.d B.hd) hh S (Binary.raw b q A)
    room ok pm pq ph pr (budget_poly B.d B.ps B.pd) B.pu ((tries_poly B.d B.pd).mul B.pL)
    (B.G.book_fast (tries B.d) (tries_pos B.d B.hd) pr B.ps (tries_poly B.d B.pd) B.fast)
    params (Binary.raw_ready q b A pq active)
  refine bound hh S _ _ (fun a j z _ ↦ rawPlayer q (Binary.raw b q A a) j z) b B ?_ ?_ _ step
  · intro a j z
    exact funext fun _ ↦ Binary.fixed_raw q b A a j z
  exact fun a j z _ ↦ Actor.originals_limit q (fix (Binary.raw b q A a) j) z

theorem flex_up (params : Flex B hh S T b) (active : FlexFast T) :
    UpTo (Residual.deficit (Binary.flexAmount S hh b T))
      (magnitude (Counting.fraction hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (flexPlayer T) (bad B.G B.d b))) := by
  have step := Binary.flex_extra (budget B.s B.d) (B.G.plan B.d B.hd) hh S (Binary.flex b T)
    room ok pm pq ph pr (budget_poly B.d B.ps B.pd) B.pu ((tries_poly B.d B.pd).mul B.pL)
    (B.G.book_fast (tries B.d) (tries_pos B.d B.hd) pr B.ps (tries_poly B.d B.pd) B.fast)
    params (Binary.flex_ready q b T pq active)
  refine bound hh S _ _ (fun a ↦ flexPlayer (Binary.flex b T a)) b B ?_ ?_ _ step
  · intro a j z
    exact funext fun u ↦ Binary.fixed_flex q b T a j z u
  exact fun a j ↦ Actor.tagged_limit (fix (Binary.flex b T a) j)

end Sampler.Vote

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
