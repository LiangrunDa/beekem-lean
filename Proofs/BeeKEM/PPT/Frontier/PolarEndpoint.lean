module

public import Proofs.BeeKEM.PPT.Frontier.PolarSplit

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

theorem endpoint (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) :
    totalFlex pos S T z k =
      mean fun a ↦ allVotes S T z (clipped q z k) a (Finset.range (q z+1)) := by
  let U := fun _ : Nat ↦ T
  let X := fun z k (a : Fin (count r z)) ↦ flexPlayer (U k) a.val z
  let C : Records.Criteria m q r := fun _ _ _ _ _ ↦ True
  let n := clipped q z k
  have zero : Moving.excluded S (transform S m q) X C z n = 0 := by
    simp [Moving.excluded,Records.loss,Groups.publicMiss,C,diff,mean]
  have eq := Moving.total_diff S (transform S m q) X
    (fun u v a ↦ Actor.tagged_limit (Phase.Private.fix (U v) a.val) u) C z n
  rw [zero,sub_zero] at eq
  refine ((congrFun (congrFun (Moving.flex_total S U) z) k).symm.trans eq).trans ?_
  unfold X
  rw [gains]
  refine congrArg mean (funext fun a ↦ ?_)
  unfold allVotes ballot
  refine Finset.sum_congr rfl fun i _ ↦ congrArg diff (funext fun b ↦
    congrArg mean (funext fun j ↦ ?_))
  dsimp only [U,C,n]
  rw [trace_range]

theorem account (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (d z k : Nat) :
    totalFlex pos S T z k - rest S T d z k = cut q (low S T d) z k := by
  rw [endpoint]
  dsimp only [rest,cut]
  rw [← split_sum S T d z (clipped q z k),sub_sub_cancel]

theorem close (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (d : Nat) :
    Residual.Close (totalFlex pos S T) (rest S T d) := by
  have eq : (fun z k ↦ totalFlex pos S T z k - rest S T d z k) = cut q (low S T d) :=
    funext fun z ↦ funext fun k ↦ account S T d z k
  rw [Residual.Close,eq]
  exact low_small b hk se client d

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
