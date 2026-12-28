module

public import Proofs.BeeKEM.PPT.Frontier.GroupedBase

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

theorem identify (R D J : Finset Nat) (inside : D ⊆ R)
    (C : Finset Nat → Prop) (closed : ∀ I ⊆ R, J ⊆ I → (C I ↔ I ⊆ D)) (sub : J ⊆ R) :
    (∑ B ∈ (R \ J).powerset, (-1 : ℝ)^B.card * (if C (J ∪ B) then 1 else 0)) =
      if J = D then 1 else 0 := by
  by_cases ok : J ⊆ D
  · have cap : (D \ J).powerset = (R \ J).powerset.filter (fun B ↦ B ⊆ D) := by
      ext B
      simp only [mem_powerset,mem_filter,subset_sdiff]
      exact ⟨fun h ↦ ⟨⟨h.1.trans inside,h.2⟩,h.1⟩,fun h ↦ ⟨h.2,h.1.2⟩⟩
    have h : (∑ B ∈ (R \ J).powerset, (-1 : ℝ)^B.card * (if C (J ∪ B) then 1 else 0)) =
        ∑ B ∈ (D \ J).powerset, (-1 : ℝ)^B.card := by
      rw [cap,sum_filter]
      refine sum_congr rfl fun B mem ↦ ?_
      rw [if_congr (closed _ (union_subset sub ((mem_powerset.mp mem).trans sdiff_subset))
        subset_union_left) rfl rfl]
      simp [union_subset_iff,ok]
    rw [h]
    split
    · rename_i eq
      simp [eq]
    rename_i ne
    have nonempty := sdiff_nonempty.mpr (show ¬ D ⊆ J from fun h ↦ ne (Subset.antisymm ok h))
    exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty nonempty
  rw [ite_eq_right (show J ≠ D from fun eq ↦ ok (Subset.refl J |>.trans_eq eq))]
  refine sum_eq_zero fun B mem ↦ ?_
  have neg : ¬ C (J ∪ B) := fun h ↦ ok (subset_union_left.trans
    ((closed _ (union_subset sub ((mem_powerset.mp mem).trans sdiff_subset))
      subset_union_left).mp h))
  rw [ite_eq_right neg,mul_zero]

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
