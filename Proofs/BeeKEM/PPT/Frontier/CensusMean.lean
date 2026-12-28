module

public import Proofs.BeeKEM.PPT.Frontier.CensusScene
public import Proofs.BeeKEM.PPT.Frontier.CensusMargin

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

namespace Census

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
open Training (flexActors actual)
open scoped ENNReal

noncomputable def rate (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (C : Gate m q) (z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) (b : Bool) : ℝ :=
  (scene S m q z k i j).avg (starts S T z j) (due C z k i) b

noncomputable def account (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (C : Gate m q) (z k : Nat) : ℝ :=
  ∑ i, mean fun j ↦ diff (rate S T C z (clipped q z k) i j)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem by_slot (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (C : Gate m q) (z k : Nat) (i : Wide.Slot (q z)) (b : Bool) :
    (mean fun a : Fin (count r z) ↦ Groups.publicMiss (pos z) (S.K z) (S.e z)
      (transform S m q z) k (flexPlayer T a.val z) i (S.S z) (C z k i) b) =
    mean (fun j ↦ rate S T C z k i j b) := by
  rw [show (fun j ↦ rate S T C z k i j b) =
      fun j ↦ mean fun a ↦ if due C z k i ((scene S m q z k i j).play b (starts S T z j a))
        then (1 : ℝ) else 0 from rfl,Phase.Learning.mean_switch]
  apply congrArg mean
  funext a
  refine Eq.trans (Training.miss_mean S true (flexActors (fun _ ↦ T)) z k a i (C z k i) b) ?_
  apply congrArg mean
  funext j
  rw [scene_play]
  apply Pilot.indicator_eq
  rfl

theorem account_eq (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (C : Gate m q) (z k : Nat) :
    account S T C z k = After.missed S T (ignore r C) z k := by
  unfold account After.missed Levels.Family.cut Records.loss ignore
  rw [Phase.Learning.mean_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mean_diff,mean_diff]
  exact congrArg diff (funext fun b ↦ (by_slot S T C z _ i b).symm)

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
