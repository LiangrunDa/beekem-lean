module

public import Proofs.BeeKEM.PPT.Frontier.OmissionExact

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

open Influence (domain chosen realized)
open ScreenLog (masked)
open Polar (mask)

theorem price_on (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (e z k : Nat) (lo : 1 ≤ k) (hi : k ≤ q z+2) (i : Wide.Slot (q z))
    (j : Draws S m q z) (l : Line (User (m z))) (mem : l ∈ rated S T z k i j)
    (J : Finset Nat) (nz : weight S T z k i j l J ≠ 0) :
    let t := finish S m q z k i j l
    let D := domain m q z k i t
    J ⊆ D → (can (pos z) e k i t D ↔
      RunBook.price (pos z) k i (masked (mask _ k D) t) ≤ e) := by
  intro t D sub
  have hit : Screen.Accept k i.val t := (mem_filter.mp mem).2
  let A := chosen (S.fill z) k (starts S T z j) J
  let B := scene S m q z k i j
  have one : ∃ b, B.freq A b l ≠ 0 := by
    by_contra! none
    apply nz
    change B.freq A true l - B.freq A false l = 0
    rw [none,none,sub_zero]
  obtain ⟨b,has⟩ := one
  obtain ⟨a,eq⟩ := realized B A b l hit.1.2 has
  change Polar.trace S T z k a i b j J = t at eq
  let I : Flags r := fun _ _ ↦ D
  let K : Flags r := fun _ _ ↦ J
  have rel := Polar.visible S T I K z k lo hi a sub i b j
  have seen := (rel.screen i.val).mpr (eq.symm ▸ hit)
  have run := Training.real_log (Training.flex_bounded (sent S T I K))
    (S := S) (z := z) (a := a) (i := i) (j := j) (bit := b) (flex := true) (k := k)
  have iffC := Ranges.price_iff m q r e z k a i _ run seen
  rw [rel.exact_on seen.1,eq,Ranges.cheap] at iffC
  have full : high m q z k D i t :=
    (Influence.test m q z k i t lo (Influence.feasible S T z k lo hi i j l hit J nz)
      D (filter_subset _ _)).mpr (Subset.refl D)
  exact iffC.trans (and_iff_right full)

end Omission

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
