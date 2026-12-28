module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceError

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

noncomputable def discrepancy (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d : Nat) : Amount :=
  fun z k ↦
    let w := clipped q z k
    let R := range (q z+1)
    ∑ i, mean fun j ↦
      ∑ l ∈ (pool S T z w i j).filter
        (fun l ↦ Screen.Accept w i.val (finish S m q z w i j l)),
          let t := finish S m q z w i j l
          let f := weight S T z w i j l
          f R - partialSum f R (domain m q z w i t) d

theorem discrepancy_eq (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d z k : Nat) (lo : 1 ≤ k) :
    Polar.rest S T d z k = discrepancy S T d z k := by
  rw [collect]
  unfold discrepancy
  refine sum_congr rfl fun i _ ↦ congrArg mean (funext fun j ↦ ?_)
  rw [sum_filter]
  exact sum_congr rfl fun l _ ↦ term_eq S T d z _ (clipped_pos q z lo) (clipped_le q z k) i j l

theorem iff_small (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (d : Nat) :
    UniformSmall (magnitude (Polar.rest S T d)) ↔
    UniformSmall (magnitude (discrepancy S T d)) := by
  constructor <;> intro h <;> refine h.mono fun z k lo ↦ ?_ <;>
    simp only [magnitude,discrepancy_eq S T d z k lo,le_refl]

end Influence

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
