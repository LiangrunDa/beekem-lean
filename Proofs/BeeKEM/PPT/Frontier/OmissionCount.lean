module

public import Proofs.BeeKEM.PPT.Frontier.OmissionLine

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
open Polar (delta high rest)

open Polar (Flags Fast sent)
open Levels.Family (cut)
open Moving (available)

open Influence (weight finish pool cost)
open Phase.Learning (mean_switch mean_sum)

noncomputable def residual (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (e d : Nat) : Amount :=
  fun z k ↦
    let w := clipped q z k
    let R := range (q z+1)
    ∑ i, mean fun j ↦ ∑ l ∈ rated S T z w i j,
      let C := can (pos z) e w i (finish S m q z w i j l)
      let f := weight S T z w i j l
      f R - total C R f d

theorem actual (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat) :
    (mean fun a ↦ Polar.allVotes S T z k a (range (q z+1))) =
    ∑ i, mean fun j ↦ ∑ l ∈ rated S T z k i j, weight S T z k i j l (range (q z+1)) := by
  let R := range (q z+1)
  unfold Polar.allVotes Polar.ballot
  rw [mean_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mean_diff]
  have eq (j : Draws S m q z) :
      (∑ l ∈ rated S T z k i j, weight S T z k i j l R) =
      cost (scene S m q z k i j) (starts S T z j) (S.fill z)
        (fun _ ↦ Screen.Accept k i.val) ∅ R :=
    (Influence.cost_sum (scene S m q z k i j) (starts S T z j) (S.fill z) R
      (fun _ ↦ Screen.Accept k i.val) (fun _ _ h ↦ h.1.2) ∅ R Subset.rfl).symm
  dsimp only [R] at eq
  simp_rw [eq]
  unfold cost
  rw [mean_diff]
  apply congrArg diff
  funext b
  rw [mean_switch]
  apply congrArg mean
  funext j
  unfold Board.avg
  apply congrArg mean
  funext a
  dsimp only
  have unit (p : Prop) (v : Decidable (p ∧ True)) (t : Decidable p) :
      @ite ℝ (p ∧ True) v 1 0 = @ite ℝ p t 1 0 := by by_cases h : p <;> simp [h]
  exact unit _ _ _

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Phase.Learning.BatchFit.Prune.Filtered (mean_subtract)

theorem account (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (e d z k : Nat) :
    totalFlex pos S T z k - cut q (low S T e d) z k = residual S T e d z k := by
  rw [Polar.endpoint,actual]
  dsimp only [cut,residual]
  rw [low_line,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mean_subtract]
  exact congrArg mean (funext fun j ↦ by rw [sum_sub_distrib])

theorem close (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (e d : Nat) :
    Residual.Close (totalFlex pos S T) (residual S T e d) := by
  have eq : (fun z k ↦ totalFlex pos S T z k - residual S T e d z k) = cut q (low S T e d) := by
    funext z k
    rw [← account,sub_sub_cancel]
  rw [Residual.Close,eq]
  exact low_small b hk se client e d

end Omission

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
