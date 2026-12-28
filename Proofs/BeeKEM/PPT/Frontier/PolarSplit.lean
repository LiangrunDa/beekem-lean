module

public import Proofs.BeeKEM.PPT.Frontier.PolarOrder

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

open Finset
open Tuples (tally)
open Levels.Family (cut)
open Phase.Learning.BatchFit.Prune.Filtered (mean_subtract)

noncomputable def allVotes (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) : Finset Nat → ℝ :=
  ballot S T z k a (fun _ _ ↦ True)

noncomputable def leftover (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d z k : Nat) (a : Fin (count r z)) (B : Finset Nat) : ℝ :=
  delta (ballot S T z k a (fun i t ↦ B.card ≤ d → ¬high m q z k B i t)) B

noncomputable def rest (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d : Nat) : Amount :=
  cut q fun z k ↦ mean fun a ↦ ∑ B ∈ (range (q z+1)).powerset, leftover S T d z k a B

theorem difference (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) (I J : Finset Nat) :
    allVotes S T z k a J - tally S T z k a I J =
      ballot S T z k a (fun i t ↦ ¬high m q z k I i t) J := by
  unfold allVotes tally ballot
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [diff,diff,diff,sub_sub_sub_comm]
  apply congrArg₂ (· - ·) <;> rw [mean_subtract] <;> apply congrArg mean <;> funext j
  all_goals
    dsimp only
    split_ifs <;> norm_num <;> tauto

theorem split_term (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d z k : Nat) (a : Fin (count r z)) (B : Finset Nat) :
    delta (allVotes S T z k a) B - (if B.card ≤ d then delta (tally S T z k a B) B else 0) =
    leftover S T d z k a B := by
  by_cases h : B.card ≤ d
  · simp only [h,↓reduceIte,leftover,true_implies,delta,← sum_sub_distrib,← mul_sub,difference]
  simp only [h,↓reduceIte,leftover,false_implies,sub_zero]
  rfl

theorem by_order (s : Finset Nat) (d : Nat) (f : Finset Nat → ℝ) :
    (∑ n ∈ range (d+1), ∑ B ∈ s.powersetCard n, f B) =
      ∑ B ∈ s.powerset, if B.card ≤ d then f B else 0 := by
  simp_rw [powersetCard_eq_filter,sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_range,Nat.lt_succ_iff]

theorem split_sum (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d z k : Nat) :
    (mean fun a ↦ allVotes S T z k a (range (q z+1))) - low S T d z k =
      mean fun a ↦ ∑ B ∈ (range (q z+1)).powerset, leftover S T d z k a B := by
  have move {n : Nat} (f : Fin n → Nat → ℝ) :
      (∑ l ∈ range (d+1), mean fun a ↦ f a l) = mean fun a ↦ ∑ l ∈ range (d+1), f a l := by
    simp only [mean,← sum_div]
    rw [sum_comm]
  unfold low layer
  rw [move,mean_subtract]
  apply congrArg mean
  funext a
  rw [by_order,← expansion (allVotes S T z k a) (range (q z+1)),← sum_sub_distrib]
  exact sum_congr rfl fun B _ ↦ split_term S T d z k a B

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
