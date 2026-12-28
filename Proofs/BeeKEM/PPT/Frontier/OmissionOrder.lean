module

public import Proofs.BeeKEM.PPT.Frontier.OmissionDraw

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

open Polar (signed_total finite_total mean_linear)
open Polar.Tuples (row)
open Levels.Family (scale_small)

noncomputable def layer (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (e d : Nat) : Amount :=
  fun z k ↦ mean fun a ↦ ∑ u ∈ (range (q z+1)).powersetCard d,
    delta (tally S T e z k a u) u

noncomputable def low (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (e d : Nat) : Amount :=
  fun z k ↦ ∑ n ∈ range (d+1), layer S T e n z k

theorem layer_eq (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (e d z k : Nat) :
    layer S T e d z k = (count (Polar.Tuples.size q d) z : ℝ) *
      ∑ B ∈ (univ : Finset (Fin d)).powerset, (-1 : ℝ) ^ (d - B.card) * deal S T e d B z k := by
  unfold layer
  simp_rw [Polar.Tuples.row_sum]
  exact mean_linear _ _ (fun a ↦ row q d z (tally S T e z k a)) _

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem layer_small (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (e d : Nat) :
    UniformSmall (magnitude (cut q (layer S T e d))) := by
  have sum := signed_total (q := q) (univ : Finset (Fin d)).powerset (fun B ↦ d - B.card)
    (deal S T e d) (deal_small b hk se client e d)
  exact scale_small (Polar.Tuples.polynomial p d) sum fun z k _ ↦ layer_eq S T e d z (clipped q z k)

theorem low_small (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (e d : Nat) :
    UniformSmall (magnitude (cut q (low S T e d))) :=
  finite_total _ (layer S T e) (layer_small b hk se client e)

end Omission

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
