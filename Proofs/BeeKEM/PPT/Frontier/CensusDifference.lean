module

public import Proofs.BeeKEM.PPT.Frontier.CensusMean
public import Proofs.BeeKEM.PPT.Frontier.CensusClient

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

variable (S T V C)

noncomputable def delta (z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) : ℝ :=
  (scene S m q z k i j).gap (starts S T z j) (starts S V z j) (due C z k i)

noncomputable def balance : Amount :=
  fun z k ↦ ∑ i, mean (delta S T V C z (clipped q z k) i)

theorem delta_eq (z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) :
    delta S T V C z k i j = diff (rate S T C z k i j) - diff (rate S V C z k i j) :=
  Board.gap_eq _ _ _ _ (fun _ h ↦ h.1.1.2)

theorem balance_eq (z k : Nat) :
    balance S T V C z k = account S T C z k - account S V C z k := by
  simp only [balance,account,mean,delta_eq,Finset.sum_sub_distrib,sub_div]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem signed (z k : Nat) :
    balance S T V C z k = After.missed S T (ignore r C) z k - After.missed S V (ignore s C) z k := by
  rw [balance_eq,account_eq,account_eq]

variable {S T V C}

theorem compare (ok : Residual.Close (totalFlex pos S T) (After.missed S T (ignore r C)))
    (small : UniformSmall (magnitude (After.missed S V (ignore s C)))) :
    Residual.Close (totalFlex pos S T) (balance S T V C) := by
  refine Records.combine ok ?_
  refine small.mono fun z k _ ↦ ?_
  rw [magnitude,signed,sub_sub_cancel]
  exact le_rfl

theorem close (d : Nat) (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (hy : Fast S Y) :
    Residual.Close (totalFlex pos S T) (balance S T (change Y T) (cheap m q d)) := by
  have aux := client_change p client hy
  refine compare (Beacon.interval d b hk se client) ((Beacon.interval d b hk se aux).iff_small.mp ?_)
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki := aux.ki_of_public b hk se (hh := pos) (fun _ ↦ Nat.le_succ _)
    (fun _ _ _ ↦ Copies.only _ _ _)
  rw [Phase.Private.flex_eq] at ki
  exact ki

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
