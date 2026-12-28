module

public import Proofs.BeeKEM.PPT.Frontier.OmissionCompare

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

def Stable (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d z : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ i j, ∀ l ∈ rated S T z k i j,
    let R := range (q z+1)
    let D := domain m q z k i (finish S m q z k i j l)
    let f := weight S T z k i j l
    f R ≠ 0 ∨ ((R \ D).card ≤ d ∧ f D ≠ 0) → (R \ D).card ≤ d ∧ f R = f D

variable {d : Nat}

theorem Stable.zero (ok : Stable S T d z) (k : Nat) (lo : 1 ≤ k) : loss S T d z k = 0 := by
  have hlo := clipped_pos q z lo
  have hhi := clipped_le q z k
  refine sum_eq_zero fun i _ ↦ ?_
  unfold mean
  apply div_eq_zero_iff.mpr
  left
  refine sum_eq_zero fun j _ ↦ sum_eq_zero fun l mem ↦ sub_eq_zero.mpr ?_
  have test := ok _ hlo hhi i j l mem
  dsimp only at test ⊢
  split
  · rename_i few
    by_contra diff
    apply diff
    exact (test (by by_contra! h; exact diff (h.1.trans (h.2 few).symm))).2
  rename_i many
  exact not_not.mp fun ne ↦ many (test (.inl ne)).1

theorem tiny (ok : ∀ᶠ z in Filter.atTop, Stable S T d z) :
    UniformSmall (magnitude (loss S T d)) := by
  obtain ⟨N,after⟩ := Filter.eventually_atTop.mp ok
  refine UniformSmall.iff_accuracy.mpr fun e ↦ ⟨N,fun z hz k hk ↦ ?_⟩
  simp [magnitude,(after z hz).zero k hk]

end Omission

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
