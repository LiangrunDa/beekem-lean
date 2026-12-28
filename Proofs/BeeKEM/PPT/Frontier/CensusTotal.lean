module

public import Proofs.BeeKEM.PPT.Frontier.CensusPairs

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

namespace Census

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
open Training (flexActors actual)
open scoped ENNReal

variable {τ : Nat → Type} {V : Phase.Private.Tagged P bits m q τ s}
    {C : Gate m q} {Y : Shelf P m q r}

open Finset

variable (S T C Y)

noncomputable def mixed : Amount :=
  fun z k ↦
    let w := clipped q z k
    ∑ i : Wide.Slot (q z), mean fun j : Draws S m q z ↦
      ∑ l ∈ pool S T Y C z w i j,
        ∑ a ∈ (range (q z + 1)).filter (fun a ↦ Asks a l),
          ∑ c ∈ (range (q z + 1)).filter (fun c ↦ Reads c l),
            box (matrix S T Y z w i j) a c l

theorem mixed_eq : mixed S T C Y = balance S T (change Y T) C := by
  funext z k
  apply sum_congr rfl
  intro i _
  refine congrArg mean (funext fun j ↦ ?_)
  rw [entries]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases h : Asks a l
  · rw [ite_eq_left h,sum_filter]
    refine sum_congr rfl fun c _ ↦ ?_
    split
    · rfl
    rename_i no
    exact (Board.zero_read _ _ _ _ _ _ no).symm
  rw [ite_eq_right h]
  exact (sum_eq_zero fun _ _ ↦ Board.zero_ask _ _ _ _ _ _ h).symm

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
