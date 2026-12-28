module

public import Proofs.BeeKEM.PPT.Frontier.PolarDraw
public import Proofs.BeeKEM.PPT.Frontier.PolarLinear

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

namespace Polar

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

variable {I J : Flags r}

open Tuples (row tally deal)
open Levels.Family (cut scale_small)
open Finset

noncomputable def layer (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d : Nat) : Amount :=
  fun z k ↦ mean fun a ↦ ∑ u ∈ (range (q z+1)).powersetCard d,
    delta (tally S T z k a u) u

noncomputable def low (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d : Nat) : Amount :=
  fun z k ↦ ∑ n ∈ range (d+1), layer S T n z k

theorem layer_eq (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (d z k : Nat) :
    layer S T d z k = (count (Tuples.size q d) z : ℝ) *
      ∑ B ∈ (univ : Finset (Fin d)).powerset, (-1 : ℝ) ^ (d - B.card) * deal S T d B z k := by
  unfold layer
  simp_rw [Tuples.row_sum]
  exact mean_linear _ _ (fun a ↦ row q d z (tally S T z k a)) _

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem layer_small (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (d : Nat) :
    UniformSmall (magnitude (cut q (layer S T d))) := by
  have sum := signed_total (q := q) (univ : Finset (Fin d)).powerset (fun B ↦ d - B.card)
    (deal S T d) (Tuples.deal_small b hk se client d)
  exact scale_small (Tuples.polynomial p d) sum fun z k _ ↦ layer_eq S T d z (clipped q z k)

theorem low_small (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (d : Nat) :
    UniformSmall (magnitude (cut q (low S T d))) :=
  finite_total _ (layer S T) (layer_small b hk se client)

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
