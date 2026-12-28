module

public import Proofs.BeeKEM.PPT.Frontier.GroupedDouble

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

variable {z k : Nat}

abbrev Test (M Q : Nat) := Wide.Slot Q → Transcript (User M) → Prop

noncomputable def prob (k : Nat) {M Q : Nat} (E : Test M Q)
    (i : Wide.Slot Q) (t : Transcript (User M)) : ℝ :=
  if Screen.Accept k i.val t ∧ E i t then 1 else 0

variable {J : Finset Nat} {E F G : Test (m z) (q z)}

def Seen (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (J : Finset Nat) (z k : Nat) (E : Test (m z) (q z)) : Prop :=
  ∀ a i b j, let t := trace S T z k user a i b j J
    Screen.Accept k i.val t → E i t

theorem equal (eq : Seen S T J z k (fun i t ↦ E i t ↔ F i t)) :
    score S T user J z k E = score S T user J z k F := by
  unfold score
  refine congrArg mean (funext fun a ↦ sum_congr rfl fun i _ ↦ congrArg diff
    (funext fun b ↦ congrArg mean (funext fun j ↦ ?_)))
  exact Pilot.indicator_eq (and_congr_right (eq a i b j))

private theorem avg_add {d : Nat} (f g : Fin d → ℝ) :
    mean (fun j ↦ f j + g j) = mean f + mean g := by simp only [mean,sum_add_distrib,add_div]

theorem split (eq : Seen S T J z k (fun i t ↦ (E i t ↔ F i t ∨ G i t) ∧ ¬ (F i t ∧ G i t))) :
    score S T user J z k E = score S T user J z k F + score S T user J z k G := by
  unfold score
  rw [← avg_add]
  refine congrArg mean (funext fun a ↦ ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have step (b : Bool) :
      mean (fun j ↦ prob k E i (trace S T z k user a i b j J)) =
      mean (fun j ↦ prob k F i (trace S T z k user a i b j J)) +
      mean (fun j ↦ prob k G i (trace S T z k user a i b j J)) := by
    rw [← avg_add]
    refine congrArg mean (funext fun j ↦ ?_)
    have yes := eq a i b j
    unfold prob
    dsimp only at yes
    split_ifs <;> norm_num <;> tauto
  simp only [diff]
  exact (congrArg₂ (· - ·) (step true) (step false)).trans (by dsimp only [prob]; ring)

theorem zero (no : Seen S T J z k (fun i t ↦ ¬ E i t)) : score S T user J z k E = 0 := by
  have eq := equal (E := E) (F := fun _ _ ↦ False)
    (show Seen S T J z k _ from fun a i b j hit ↦ iff_false_intro (no a i b j hit))
  rw [eq]
  simp [score,mean,diff]

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
