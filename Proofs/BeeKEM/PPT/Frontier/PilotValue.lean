module

public import Proofs.BeeKEM.PPT.Frontier.PilotIndex
public import Proofs.BeeKEM.PPT.Frontier.PilotLaw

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

namespace Pilot

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Sampler.Bucket (half)
open Training (label draw)
open Lottery.Retry (mean)
open Phase.Private (count)

open Adaptive (Listing axisRate)
open Notice (transform)
open Family (cut)
open RandomBits (clipped clipped_pos clipped_le)
open Records.Digits (full)
open Residual (Amount magnitude)
open scoped ENNReal

open Classical

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem mul_mean {n : Nat} (c : ℝ) (f : Fin n → ℝ) :
    c * mean f = mean (fun j ↦ c * f j) := by
  rw [mean,mean,← mul_div_assoc,Finset.mul_sum]

theorem index_side (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z))
    (b : Bool) (v : Vec S m q N z) :
    (factor N z : ℝ) * (mean fun j : Fin (factor N z) ↦
      played S T N z k (atIndex S m q r N z a v j) i b) =
    mean fun l : Draws S m q z ↦
      if Found S T N z k a i b (block S m q N z v) (side S m q z l) then (1 : ℝ) else 0 := by
  simp only [played,played_at,axis_mean]
  rw [Phase.Learning.mean_switch,mul_mean]
  apply congrArg mean
  funext l
  refine Eq.trans ?_ (index_mean S T N z k a i b v _ (Training.side_valid S m q z l))
  apply congrArg ((factor N z : ℝ) * ·)
  apply congrArg mean
  funext j
  exact @indicator_eq _ _ (Classical.propDecidable _) _ Iff.rfl

theorem index_diff (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z))
    (v : Vec S m q N z) :
    (factor N z : ℝ) * (mean fun j : Fin (factor N z) ↦
      diff (played S T N z k (atIndex S m q r N z a v j) i)) =
    diff fun b ↦ mean fun l : Draws S m q z ↦
      if Found S T N z k a i b (block S m q N z v) (side S m q z l) then (1 : ℝ) else 0 := by
  rw [Lottery.Retry.mean_diff,diff,diff,mul_sub,index_side,index_side]

theorem value (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) (z k : Nat) :
    earned S T N z k = (factor N z : ℝ) * reward S T N z k := by
  rw [reward,Extra.split (Training.tape S m q r N) (addressBits N) z,
    Extra.split r (Training.extra S m q N) z,earned,mul_mean]
  apply congrArg mean
  funext a
  rw [mul_mean]
  simp only [Phase.Learning.mean_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Sampler.mean_equiv (block S m q N z)]
  apply congrArg mean
  funext v
  exact (index_diff S T N z k a i v).symm

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
