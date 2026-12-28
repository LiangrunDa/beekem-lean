module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBucketLayout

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

variable {P : Nat → Suite} {bits m q h r s L W N n a : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler.Bucket

open Pack.Labeling (Buckets Limits Site)
open Joint (limits)
open Joint.Meter.Color (Lookup)
open Peel.Product
open Lottery.Retry (Dense hits)

namespace Layout

variable (V : Layout m q r n W) (a : Nat → Nat) (b : Nat)
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

def All : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) ω,
    V.Fits a b z j k (Last.front k (Joint.run k (protocol S hh m q z)
      (f z) (X j.val z) ω false))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def gap (z k : Nat) (j : Fin (count r z)) : ℝ :=
  let u := clipped q z k
  (law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
    {ω | ¬ V.Fits a b z j u (Last.front u
      (Joint.run u (protocol S hh m q z) (f z) (X j.val z) ω false))}

def Rare := UniformSmall (magnitude fun z k ↦ mean (V.gap a b hh S f X z k))

def RawRare := V.Rare a b hh S (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z)

def FlexRare :=
  V.Rare a b hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T)

theorem often (few : V.Rare a b hh S f X) :
    V.sampler.Often (loss n a b) hh S f X := by
  apply UniformSmall.mono few
  intro z k _
  apply ENNReal.ofReal_le_ofReal
  have pos : 0 ≤ mean (V.sampler.sparse (loss n a b) hh S f X z k) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)
  rw [abs_of_nonneg pos]
  apply le_trans _ (le_abs_self _)
  apply Common.Sample.mean_le
  intro j
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω miss fit
  apply miss
  apply V.dense a b _ j _ _ _ fit
  rw [← Last.single]
  exact Replayed.derived _ _ _ _ _ _ _

theorem rare (ok : V.All a b hh S f X) : V.Rare a b hh S f X := by
  refine ⟨_,Negligible.zero,fun z k hk ↦ ?_⟩
  have eq : V.gap a b hh S f X z k = fun _ ↦ 0 := by
    funext j
    have yes := ok z _ (cap_pos (q z+1) hk) (cap_le _ _) j
    simp [gap,clipped,yes]
  simp [magnitude,eq,mean_const (Private.positive r z)]

end Layout

end Sampler.Bucket

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
