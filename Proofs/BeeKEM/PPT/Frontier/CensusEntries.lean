module

public import Proofs.BeeKEM.PPT.Frontier.CensusApprox
public import Proofs.BeeKEM.PPT.Frontier.CensusCells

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

open Board (replaceAll)

theorem starts_change (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (Y : Shelf P m q r) (z : Nat) (j : Draws S m q z) :
    starts S (change Y T) z j = replaceAll (starts S T z j) (Y z) := by
  funext a
  dsimp only [starts]
  rw [player_change]
  rfl

theorem limited (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z : Nat) (j : Draws S m q z) (a : Fin (count r z)) :
    (starts S T z j a).Within (q z+1) :=
  Select.Meter.Actor.tagged_limit (Phase.Private.fix T a.val) z _ _

noncomputable def pool (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (Y : Shelf P m q r)
    (C : Gate m q) (z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) :=
  (scene S m q z k i j).selected (starts S T z j) (replaceAll (starts S T z j) (Y z)) (due C z k i)

noncomputable def matrix (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (Y : Shelf P m q r) (z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) :=
  (scene S m q z k i j).cell (starts S T z j) (Y z)

theorem entries (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (Y : Shelf P m q r)
    (C : Gate m q) (z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) :
    delta S T (change Y T) C z k i j =
      ∑ l ∈ pool S T Y C z k i j, ∑ a ∈ Finset.range (q z + 1),
        ∑ c ∈ Finset.range (q z + 1), box (matrix S T Y z k i j) a c l := by
  unfold delta
  rw [starts_change]
  exact Board.gap_grid _ _ _ _ (limited S T z j)

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
