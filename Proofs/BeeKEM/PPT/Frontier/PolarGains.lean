module

public import Proofs.BeeKEM.PPT.Frontier.PolarLaw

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

namespace Polar

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Phase.Private (count)
open Classical

open Notice (transform)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Residual (magnitude Amount)
open Lottery.Retry (mean mean_diff)
open Training (flexActors)
open scoped ENNReal

variable {I J : Flags r}

open Levels.Family (cut)
open Phase.Learning.BatchFit.Prune.Filtered (mean_subtract)
open Moving (available slices)
open Training (actual)
open Select.Meter (Actor)
open Online.Adaptive (axisRate)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem gains (S : Setup P bits) (U : Nat → Phase.Private.Tagged P bits m q σ r)
    (C : Records.Criteria m q r) (z k : Nat) :
    slices S (transform S m q) (fun z k a ↦ flexPlayer (U k) a.val z) C z k =
    mean fun a ↦ ∑ i : Wide.Slot (q z), diff fun b ↦ mean fun j : Draws S m q z ↦
      let t := Training.actual S true (flexActors U) z k a i b j
      if Screen.Accept k i.val t ∧ C z k a i t then (1 : ℝ) else 0 := by
  refine congrArg mean (funext fun a ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  exact covered S (flexActors U) z k a i (C z k a i)

theorem paid (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (I J : Flags r)
    (d z k : Nat) (lo : 1 ≤ k) (hi : k ≤ q z+2)
    (sub : ∀ a, J z a ⊆ I z a) (size : ∀ a, (I z a).card ≤ d) :
    slices S (transform S m q) (fun z k a ↦ flexPlayer (sent S T I J k) a.val z)
      (available (Ranges.plans m q r d)) z k = value S T I J z k := by
  rw [gains]
  refine congrArg mean (funext fun a ↦ Finset.sum_congr rfl fun i _ ↦ congrArg diff
    (funext fun b ↦ congrArg mean (funext fun j ↦ ?_)))
  exact Pilot.indicator_eq (charge S T I J d z k lo hi a (sub a) (size a) i b j)

theorem safe (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (hI : Fast r I) (hJ : Fast r J)
    (d : Nat) (sub : ∀ z a, J z a ⊆ I z a) (size : ∀ z a, (I z a).card ≤ d) :
    UniformSmall (magnitude (cut q (value S T I J))) := by
  let U := sent S T I J
  let X := fun z k (a : Fin (count r z)) ↦ flexPlayer (U k) a.val z
  let C := available (Ranges.plans m q r d)
  have ok := Moving.flex_compare b hk se (sent_control p client hI hJ) (Ranges.printer p d)
  unfold Residual.Close at ok
  refine ok.mono fun z k lo ↦ ?_
  have eq := Moving.total_diff S (transform S m q) X
    (fun u v a ↦ Actor.tagged_limit (Phase.Private.fix (U v) a.val) u) C z (clipped q z k)
  exact le_of_eq (congrArg (fun x : ℝ ↦ ENNReal.ofReal |x|)
    (eq.trans (paid S T I J d z _ (clipped_pos q z lo) (clipped_le q z k) (sub z) (size z))).symm)

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
