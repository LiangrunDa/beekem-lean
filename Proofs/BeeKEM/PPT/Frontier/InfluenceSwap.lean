module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceLines

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Influence

open Finset
open Lottery.Retry (mean mean_diff)
open Polar (delta)
open Phase.Learning (mean_switch mean_sum)

theorem mean_sets {α : Type} {u : Nat} (s : Finset α) (f : Fin u → α → ℝ) :
    (mean fun a ↦ ∑ W ∈ s, f a W) = ∑ W ∈ s, mean (fun a ↦ f a W) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

theorem mean_delta {u : Nat} (W : Finset Nat) (f : Fin u → Finset Nat → ℝ) :
    (mean fun a ↦ delta (f a) W) = delta (fun J ↦ mean fun a ↦ f a J) W := by
  unfold delta
  rw [mean_sets]
  simp only [mean,← mul_sum,mul_div_assoc]

theorem sum_delta {u : Nat} (W : Finset Nat) (f : Finset Nat → Fin u → ℝ) :
    delta (fun J ↦ ∑ i, f J i) W = ∑ i, delta (fun J ↦ f J i) W := by
  simp only [delta,mul_sum]
  rw [sum_comm]

theorem swap {u v n : Nat} (R : Finset Nat)
    (f : Fin u → Finset Nat → Finset Nat → Fin v → Bool → Fin n → ℝ) :
    (mean fun a ↦ ∑ W ∈ R.powerset, delta (fun J ↦ ∑ i, diff fun b ↦ mean (f a W J i b)) W) =
      ∑ i, mean fun j ↦ ∑ W ∈ R.powerset,
        delta (fun J ↦ diff fun b ↦ mean fun a ↦ f a W J i b j) W := by
  rw [mean_sets]
  simp_rw [mean_sets,mean_delta]
  simp_rw [mean_sum,sum_delta]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun W _ ↦ ?_
  refine congrArg (fun g ↦ delta g W) (funext fun J ↦ ?_)
  rw [mean_diff,mean_diff]
  exact congrArg diff (funext fun b ↦ mean_switch _)

end Influence

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
