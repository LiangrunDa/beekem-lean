module

public import Proofs.BeeKEM.PPT.Frontier.OmissionReverse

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

namespace Omission

open Finset
open Lottery.Retry (mean mean_diff)
open Polar (delta)
open Phase.Learning (mean_switch mean_sum)
open Influence (mean_sets mean_delta sum_delta)

theorem swap {u v n : Nat} (L : Finset (Finset Nat))
    (f : Fin u → Finset Nat → Finset Nat → Fin v → Bool → Fin n → ℝ) :
    (mean fun a ↦ ∑ W ∈ L, delta (fun J ↦ ∑ i, diff fun b ↦ mean (f a W J i b)) W) =
      ∑ i, mean fun j ↦ ∑ W ∈ L,
        delta (fun J ↦ diff fun b ↦ mean fun a ↦ f a W J i b j) W := by
  rw [mean_sets]
  simp_rw [mean_sets,mean_delta]
  simp_rw [mean_sum,sum_delta]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun W _ ↦ ?_
  refine congrArg (fun g ↦ delta g W) (funext fun J ↦ ?_)
  rw [mean_diff,mean_diff]
  exact congrArg diff (funext fun b ↦ mean_switch _)

end Omission

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
