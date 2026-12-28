module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceFeasible
public import Proofs.BeeKEM.PPT.Frontier.InfluenceSum
public import Proofs.BeeKEM.PPT.Frontier.InfluenceAsk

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

noncomputable def domain (m q : Nat → Nat) (z k : Nat) (i : Wide.Slot (q z))
    (t : Transcript (User (m z))) :=
  (range (q z+1)).filter fun x ↦ high m q z k {x} i t

noncomputable def partialSum (f : Finset Nat → ℝ) (R D : Finset Nat) (d : Nat) : ℝ :=
  ∑ B ∈ R.powerset, if B.card ≤ d ∧ B ⊆ D then delta f B else 0

theorem test (m q : Nat → Nat) (z k : Nat) (i : Wide.Slot (q z))
    (t : Transcript (User (m z))) (lo : 1 ≤ k) (ok : TracePlan.Feasible (Varying.height q z) i t)
    (W : Finset Nat) (sub : W ⊆ range (q z+1)) :
    high m q z k W i t ↔ W ⊆ domain m q z k i t := by
  rw [high,projected_full (Varying.positive q z) k lo, and_iff_right ok]
  exact ⟨fun good x mem ↦ mem_filter.mpr ⟨sub mem,good x mem⟩,
    fun inc x mem ↦ (mem_filter.mp (inc mem)).2⟩

theorem term_eq (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d z k : Nat) (lo : 1 ≤ k) (hi : k ≤ q z+2) (i : Wide.Slot (q z)) (j : Draws S m q z)
    (l : Line (User (m z))) :
    let t := finish S m q z k i j l
    let f := weight S T z k i j l
    let R := range (q z+1)
    term S T d z k i j l =
      if Screen.Accept k i.val t then f R - partialSum f R (domain m q z k i t) d else 0 := by
  intro t f R
  change (∑ W ∈ R.powerset, if due m q d z k i W t then delta f W else 0) = _
  by_cases hit : Screen.Accept k i.val t
  · rw [ite_eq_left hit]
    by_cases nz : ∃ J, f J ≠ 0
    · obtain ⟨J,nz⟩ := nz
      have ok := feasible S T z k lo hi i j l hit J nz
      rw [← Polar.expansion f R,partialSum,← sum_sub_distrib]
      apply sum_congr rfl
      intro W mem
      have check := test m q z k i t lo ok W (mem_powerset.mp mem)
      simp only [due,hit,true_and,check]
      by_cases le : W.card ≤ d <;> by_cases good : W ⊆ domain m q z k i t <;>
        simp [le,good]
    push Not at nz
    simp [partialSum,delta,nz]
  simp [due,hit]

end Influence

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
