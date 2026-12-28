module

public import Proofs.BeeKEM.PPT.Frontier.GroupedScore
public import Proofs.BeeKEM.PPT.Frontier.GroupedCancel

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

noncomputable def series (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (c : Index) (e : Nat) (R J : Finset Nat) : Amount :=
  fun z k ↦ ∑ B ∈ (R \ J).powerset, (-1 : ℝ) ^ B.card * value S T c e (J ∪ B) J z k

noncomputable def collect (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (c : Index) (e : Nat) (R : Finset Nat) : Amount :=
  fun z k ↦ ∑ J ∈ R.powerset, series S T c e R J z k

private theorem swap {α : Type} {n v u : Nat}
    (D : Finset α) (w : α → ℝ) (f : α → Fin n → Fin v → Bool → Fin u → ℝ) :
    (∑ x ∈ D, w x * mean (fun a ↦ ∑ i, diff fun b ↦ mean (f x a i b))) =
      mean (fun a ↦ ∑ i, diff fun b ↦ mean fun j ↦ ∑ x ∈ D, w x * f x a i b j) := by
  have lin {N : Nat} (g : α → Fin N → ℝ) :
      (∑ x ∈ D, w x * mean (g x)) = mean (fun a ↦ ∑ x ∈ D, w x * g x a) := by
    simpa only [one_mul] using (Polar.mean_linear D w (fun a x ↦ g x a) 1).symm
  rw [lin]
  refine congrArg mean (funext fun a ↦ ?_)
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [diff,mul_sub,sum_sub_distrib]
  exact congrArg₂ (· - ·) (lin _) (lin _)

theorem series_eq (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (c : Index) (e : Nat) (R J : Finset Nat) (z k : Nat) :
    series S T c e R J z k =
    mean fun a ↦ ∑ i, diff fun b ↦ mean fun j : Draws S m q z ↦
      let t := trace S T z k c a i b j J
      ∑ B ∈ (R \ J).powerset, (-1 : ℝ) ^ B.card *
        (if Screen.Accept k i.val t ∧ offered (pos z) c e k (J ∪ B) i t then 1 else 0) := by
  unfold series value score
  exact swap _ _ (fun B a i b j ↦
    let t := trace S T z k c a i b j J
    if Screen.Accept k i.val t ∧ offered (pos z) c e k (J ∪ B) i t then 1 else 0)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem collect_small (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) {c : Index} (hc : Efficient c)
    (e : Nat) (R : Finset Nat) :
    UniformSmall (magnitude (cut q (collect S T c e R))) := by
  refine Polar.finite_total _ (series S T c e R) fun J ↦ ?_
  exact Polar.signed_total _ Finset.card (fun B ↦ value S T c e (J ∪ B) J)
    (fun B ↦ safe b hk se client hc e (J ∪ B) J subset_union_left)

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
