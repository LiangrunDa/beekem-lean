module

public import Proofs.BeeKEM.PPT.Frontier.OmissionPrice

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
open ScreenLog (masked)
open Polar (mask)

def priced (m q : Nat → Nat) (e d z k : Nat) (i : Wide.Slot (q z))
    (t : Transcript (User (m z))) (f : Finset Nat → ℝ) : Prop :=
  let D := domain m q z k i t
  (∃ J ⊆ D, (range (q z+1) \ J).card ≤ d ∧ f J ≠ 0) →
    RunBook.price (Varying.positive q z) k i (masked (mask _ k D) t) ≤ e

theorem pay (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (e d z k : Nat) (lo : 1 ≤ k) (hi : k ≤ q z+2) (i : Wide.Slot (q z))
    (j : Draws S m q z) (l : Line (User (m z))) (mem : l ∈ rated S T z k i j) :
    let t := finish S m q z k i j l
    let R := range (q z+1)
    let D := domain m q z k i t
    let f := weight S T z k i j l
    priced m q e d z k i t f →
    total (can (pos z) e k i t) R f d = if (R \ D).card ≤ d then f D else 0 := by
  intro t R D f h
  by_cases seen : ∃ J ⊆ D, (R \ J).card ≤ d ∧ f J ≠ 0
  · have le := h seen
    obtain ⟨J,sub,_,nz⟩ := seen
    exact line_exact S T e d z k lo hi i j l mem
      (fun _ ↦ (price_on S T e z k lo hi i j l mem J nz sub).mpr le)
  have rhs : (if (R \ D).card ≤ d then f D else 0) = 0 := by
    split
    · rename_i bound
      exact not_not.mp fun ne ↦ seen ⟨D,Subset.rfl,bound,ne⟩
    rfl
  rw [rhs,total,Polar.by_order]
  refine sum_eq_zero fun X hX ↦ ?_
  split
  · rename_i le
    refine sum_eq_zero fun B hB ↦ ?_
    apply mul_eq_zero_of_right
    split
    · rename_i ok
      by_contra nz
      have inside := mem_powerset.mp hX
      have inc := union_subset (show R \ X ⊆ R from sdiff_subset) ((mem_powerset.mp hB).trans inside)
      have ready := Influence.feasible S T z k lo hi i j l (mem_filter.mp mem).2 (R \ X) nz
      have sub := can_sub m q e z k lo i t ready _ inc ok
      refine seen ⟨R \ X,subset_union_left.trans sub,?_,nz⟩
      rw [Finset.sdiff_sdiff_eq_self inside]
      exact le
    rfl
  rfl

end Omission

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
