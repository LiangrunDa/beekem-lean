module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookExact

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
    [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)

open Lottery.Retry (mean)
include room

theorem raw_account (z k : Nat) (hk : 1 ≤ k) :
    totalRaw m q h hh S (A (clipped q z k)) z k =
      H.residual hh S (fun _ ↦ Data.unchanged) r (fun a j z _ ↦ rawPlayer q (A a) j z) z k +
      Phase.Auto.charge L q h (Randomize.rawTerm
        (Randomize.raw (count r) (H.rawTests hh S A)) S.S false) z k := by
  let Y : Training.Panel.Players P bits m q := (fun a j z _ ↦ rawPlayer q (A a) j z)
  have lim : ∀ a j z u, Game.QueryBound (Y a j z u) (q z+1) :=
    (fun a j z _ ↦ Actor.originals_limit q (fix (A a) j) z)
  rw [← raw_charge (fun _ ↦ Nat.zero_lt_one)]
  unfold residual Randomize.avg
  rw [← Common.Sample.mean_add]
  apply congrArg mean
  funext j
  have step := Joint.raw_account (hh := hh) (e := S.e) (cuts q)
    S.fill S.pad S.consistent room S.independent (H.choices P bits h j.val)
    (Actor.originals_limit q (fix (A (clipped q z k)) j.val)) (H.reads P bits h j.val _) z k hk
  simp only [Nat.cast_one, div_one] at step
  rw [← H.balance_eq hh S (fun _ ↦ Data.unchanged) Y lim j.val z k]
  simp only [Phase.Auto.charge] at step ⊢
  rw [H.raw_term hh S A j.val false z k]
  exact step

theorem flex_account (z k : Nat) (hk : 1 ≤ k) :
    totalFlex hh S (T (clipped q z k)) z k =
      H.residual hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun a ↦ flexPlayer (T a)) z k +
      Phase.Auto.charge L q h (Randomize.flexTerm
        (Randomize.flex (count r) (H.flexTests hh S T)) S.S false) z k := by
  let Y : Training.Panel.Players P bits m q := (fun a ↦ flexPlayer (T a))
  have lim : ∀ a j z u, Game.QueryBound (Y a j z u) (q z+1) :=
    (fun a j ↦ Actor.tagged_limit (fix (T a) j))
  rw [← flex_charge (fun _ ↦ Nat.zero_lt_one)]
  unfold residual Randomize.avg
  rw [← Common.Sample.mean_add]
  apply congrArg mean
  funext j
  have step := Joint.flex_account (hh := hh) (e := S.e) (cuts q)
    S.fill S.pad S.consistent room S.independent (ByKey.lift (H.choices P bits h j.val)) S.parse S.uniformKey
    (Actor.tagged_limit (fix (T (clipped q z k)) j.val)) (H.reads P bits h j.val _) z k hk
  simp only [Nat.cast_one, div_one] at step
  rw [← H.balance_eq hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) Y lim j.val z k]
  simp only [Phase.Auto.charge] at step ⊢
  rw [H.flex_term hh S T j.val false z k]
  exact step

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
