module

public import Proofs.BeeKEM.PPT.Frontier.GroupedEquilibrium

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

namespace Grouped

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

open Census (Board Voters Line scene starts)
open Finset
open Polar (delta)

open Polar (Flags Fast)
open Levels.Family (cut)
open Moving (available)

open Influence (weight finish pool cost)
open Phase.Learning (mean_switch mean_sum)

open ScreenLog (masked)
open Omission (grants)
open Moving (slices)
open Select.Meter (Actor)

def Complete (m q : Nat → Nat) (c : Index) (R : Finset Nat) (z : Nat) : Prop :=
  ∀ d, d < q z+1 → ∀ u, u < m z+1 → c d u ∈ R

noncomputable def remainder (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (c : Index) (R : Finset Nat) : Amount :=
  fun z k ↦
    let w := clipped q z k
    score S T c R z w (fun _ _ ↦ True) - peak S T c R z w

variable {c : Index} {e : Nat} {R : Finset Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem original (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (cap : Complete m q c R z) :
    totalFlex pos S T z k = score S T c R z (clipped q z k) (fun _ _ ↦ True) := by
  rw [Polar.endpoint]
  unfold score Polar.allVotes Polar.ballot
  refine congrArg mean (funext fun a ↦ Finset.sum_congr rfl fun i _ ↦ congrArg diff
    (funext fun b ↦ congrArg mean (funext fun j ↦ ?_)))
  dsimp only [trace]
  rw [Polar.trace_range,whole S T z _ i j a b c R cap,Census.scene_play]

theorem close (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (hc : Efficient c)
    (cap : ∀ᶠ z in Filter.atTop, Complete m q c R z)
    (ok : ∀ᶠ z in Filter.atTop, Budget S T c e R z) :
    Residual.Close (totalFlex pos S T) (remainder S T c R) := by
  have small := collect_small b hk se client hc e R
  obtain ⟨N,late⟩ := Filter.eventually_atTop.mp (cap.and ok)
  refine UniformSmall.iff_accuracy.mpr fun d ↦ ?_
  obtain ⟨M,le⟩ := small.accuracy d
  refine ⟨max M N, fun z hz k lo ↦ ?_⟩
  obtain ⟨left,right⟩ := max_le_iff.mp hz
  have est := le z left k lo
  obtain ⟨cover,money⟩ := late z right
  simp only [cut,magnitude,remainder,original S T z k cover,sub_sub_cancel,
    money.eq _ (clipped_pos q z lo) (clipped_le q z k)] at est ⊢
  exact est

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
