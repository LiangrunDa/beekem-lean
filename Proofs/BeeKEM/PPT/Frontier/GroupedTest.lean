module

public import Proofs.BeeKEM.PPT.Frontier.GroupedVisible
public import Proofs.BeeKEM.PPT.Frontier.GroupedFull
public import Proofs.BeeKEM.PPT.Frontier.GroupedWhole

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

variable {M Q h : Nat}

noncomputable def domain (hh : 0 < h) (c : Index) (R : Finset Nat) (k : Nat)
    (i : Wide.Slot Q) (t : Transcript (User M)) :=
  R.filter fun x ↦ Cuts.Full hh k i (masked (mask c k {x}) t)

theorem test (hh : 0 < h) (c : Index) (R : Finset Nat) (k : Nat) (lo : 1 ≤ k)
    (i : Wide.Slot Q) (t : Transcript (User M)) (ready : TracePlan.Feasible h i t)
    (I : Finset Nat) (sub : I ⊆ R) :
    Cuts.Full hh k i (masked (mask c k I) t) ↔ I ⊆ domain hh c R k i t := by
  rw [projected_full hh c k lo, and_iff_right ready]
  exact ⟨fun good x mem ↦ mem_filter.mpr ⟨sub mem,good x mem⟩,
    fun inc x mem ↦ (mem_filter.mp (inc mem)).2⟩

theorem real (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (c : Index) (I J : Finset Nat) (z k : Nat) (lo : 1 ≤ k) (hi : k ≤ q z+2)
    (a : Fin (count r z)) (sub : J ⊆ I)
    (i : Wide.Slot (q z)) (b : Bool) (j : Draws S m q z) :
    let t := trace S T z k c a i b j J
    let u := masked (mask c k I) t
    Screen.Accept k i.val t → Replay.RealLog (q z) (pos z) k u ∧
      Screen.Accept k i.val u ∧ TracePlan.Feasible (H z) i t := by
  intro t u hit
  let X : Flags r := fun _ _ ↦ I
  let Y : Flags r := fun _ _ ↦ J
  have rel := visible S T c X Y z k lo hi a sub i b j
  have seen := (rel.screen i.val).mpr hit
  have run := Training.real_log (Training.flex_bounded (sent S T c X Y))
    (S := S) (z := z) (a := a) (i := i) (j := j) (bit := b) (flex := true) (k := k)
  have eq := rel.exact_on seen.1
  rw [eq] at run seen
  exact ⟨run,seen,((same c k t I).feasible _ i).mp (Cone.feasible run seen.2.2)⟩

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
