module

public import Proofs.BeeKEM.PPT.Frontier.OmissionCount
public import Proofs.BeeKEM.PPT.Frontier.OmissionBox
public import Proofs.BeeKEM.PPT.Frontier.OmissionDown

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

open Influence (domain)

theorem can_sub (m q : Nat → Nat) (e z k : Nat) (lo : 1 ≤ k)
    (i : Wide.Slot (q z)) (t : Transcript (User (m z)))
    (ready : TracePlan.Feasible (Varying.height q z) i t)
    (I : Finset Nat) (sub : I ⊆ range (q z+1))
    (ok : can (Varying.positive q z) e k i t I) : I ⊆ domain m q z k i t := by
  rw [← Influence.test m q z k i t lo ready I sub]
  refine (exists_cover (Varying.positive q z)
    (((Influence.same k t I).feasible _ i).mpr ready)).mp ?_
  obtain ⟨j,ok⟩ := ok
  exact ⟨_,ok⟩

theorem exact_if (m q : Nat → Nat) (e d z k : Nat) (lo : 1 ≤ k)
    (i : Wide.Slot (q z)) (t : Transcript (User (m z)))
    (ready : TracePlan.Feasible (Varying.height q z) i t) (f : Finset Nat → ℝ)
    (priced : ((range (q z+1)) \ domain m q z k i t).card ≤ d →
      can (Varying.positive q z) e k i t (domain m q z k i t)) :
    let R := range (q z+1)
    let D := domain m q z k i t
    total (can (Varying.positive q z) e k i t) R f d =
      if (R \ D).card ≤ d then f D else 0 := by
  intro R D
  have sub : D ⊆ R := filter_subset _ _
  have cap := can_sub m q e z k lo i t ready
  by_cases h : (R \ D).card ≤ d
  · apply total_box _ R D f d sub
    exact fun I inc ↦ ⟨cap I inc,fun le ↦ down _ e k lo i t le (priced h)⟩
  rw [ite_eq_right h]
  refine total_zero _ R f d fun I inc ok ↦ ?_
  exact (not_le.mp h).trans_le (card_le_card (sdiff_subset_sdiff (Subset.refl R) (cap I inc ok)))

theorem line_exact (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (e d z k : Nat) (lo : 1 ≤ k) (hi : k ≤ q z+2) (i : Wide.Slot (q z))
    (j : Draws S m q z) (l : Line (User (m z))) (mem : l ∈ rated S T z k i j) :
    let t := finish S m q z k i j l
    let R := range (q z+1)
    let D := domain m q z k i t
    let f := weight S T z k i j l
    ((R \ D).card ≤ d → can (pos z) e k i t D) →
    total (can (pos z) e k i t) R f d = if (R \ D).card ≤ d then f D else 0 := by
  intro t R D f h
  by_cases nz : ∃ J, f J ≠ 0
  · obtain ⟨J,nz⟩ := nz
    exact exact_if m q e d z k lo i t
      (Influence.feasible S T z k lo hi i j l (mem_filter.mp mem).2 J nz) f h
  push Not at nz
  simp [total,column,nz]

end Omission

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
