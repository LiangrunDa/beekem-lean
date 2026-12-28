module

public import Proofs.BeeKEM.PPT.Frontier.GroupedTest
public import Proofs.BeeKEM.PPT.Frontier.GroupedClient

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

def offered {M Q h : Nat} (hh : 0 < h) (c : Index) (e k : Nat) (I : Finset Nat)
    (i : Wide.Slot Q) (t : Transcript (User M)) : Prop :=
  grants hh e k i (masked (mask c k I) t)

noncomputable def score (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (c : Index) (J : Finset Nat) (z k : Nat)
    (E : Wide.Slot (q z) → Transcript (User (m z)) → Prop) : ℝ :=
  mean fun a ↦ ∑ i, diff fun b ↦ mean fun j : Draws S m q z ↦
    let t := trace S T z k c a i b j J
    if Screen.Accept k i.val t ∧ E i t then 1 else 0

noncomputable def value (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (c : Index) (e : Nat) (I J : Finset Nat) : Amount :=
  fun z k ↦ score S T c J z k (offered (pos z) c e k I)

abbrev send (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (c : Index) (I J : Finset Nat) := sent S T c (fun _ _ ↦ I) (fun _ _ ↦ J)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem paid (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (c : Index) (I J : Finset Nat) (e z k : Nat) (lo : 1 ≤ k) (hi : k ≤ q z+2)
    (sub : J ⊆ I) :
    slices S (transform S m q) (fun z k a ↦ flexPlayer (send S T c I J k) a.val z)
      (available (Ranges.plans m q r e)) z k = value S T c e I J z k := by
  rw [Polar.gains]
  refine congrArg mean (funext fun a ↦ sum_congr rfl fun i _ ↦ congrArg diff
    (funext fun b ↦ congrArg mean (funext fun j ↦ ?_)))
  apply Pilot.indicator_eq
  have eq := visible S T c (fun _ _ ↦ I) (fun _ _ ↦ J) z k lo hi a sub i b j
  rw [← eq.screen i.val]
  refine and_congr_right fun hit ↦ ?_
  rw [eq.exact_on hit.1]
  rfl

theorem safe (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) {c : Index} (hc : Efficient c)
    (e : Nat) (I J : Finset Nat) (sub : J ⊆ I) :
    UniformSmall (magnitude (cut q (value S T c e I J))) := by
  let U := send S T c I J
  let X := fun z k (a : Fin (count r z)) ↦ flexPlayer (U k) a.val z
  let C := available (Ranges.plans m q r e)
  have ctrl : FlexControl (channel S W m) W U :=
    (ghost_client p client hc (constant r J)).screen p (screen_time p hc (constant r I))
  have ok := Moving.flex_compare b hk se ctrl (Ranges.printer p e)
  unfold Residual.Close at ok
  refine ok.mono fun z k lo ↦ ?_
  have eq := Moving.total_diff S (transform S m q) X
    (fun u v a ↦ Actor.tagged_limit (Phase.Private.fix (U v) a.val) u) C z (clipped q z k)
  exact le_of_eq (congrArg (fun x : ℝ ↦ ENNReal.ofReal |x|)
    (eq.trans (paid S T c I J e z _ (clipped_pos q z lo) (clipped_le q z k) sub)).symm)

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
