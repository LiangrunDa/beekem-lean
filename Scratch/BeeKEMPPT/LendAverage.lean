module

public import Scratch.BeeKEMPPT.LendList
public import Scratch.BeeKEMPPT.LendSheet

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

namespace Lend

open Copies (Bank bank)
open Adaptive (Policy Listing Jobs)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Layers (address decode decode_value splitRow rows rowCount direction FlexSheet FlexSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)
open Residual (magnitude Amount)
open Lottery.Retry (mean)
open Levels.Family (cut scale_small)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h r L : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => Moving.size L H

variable (G : Books m q L) (S : Setup P bits)
    (U : Nat → Phase.Private.Tagged P bits m q σ (width bits m q r))

open Layers (loss flexGain average)
open Select.Meter (Actor)
open Notice (transform)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
theorem flex_average (z k : Nat) :
    (mean fun a : Fin (Phase.Private.count r z) ↦
      ∑ i, terms (G.chart z k i) (G.cover z k i) (pos z) k
        (users S U z k a) i (S.fill z) (S.pad z) (S.enc z) (S.S z)) =
      (loss (q z) (N z) (H z) : ℝ) * flexGain S (tests G S U) z k := by
  let D := tests G S U z k
  let w := Plain.supply (S.S z) (bits z) (m z) (q z) (H z)
  let μ := Flex.tapes w (bits z) (H z) (Wide.count (m z) (q z) (H z))
  let f := fun (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (v : Fin (N z))
      (j : Wide.Slot (q z)) (b : Bool) ↦
    let Y := entries G r z k a i
    dispatchGap (layer G z k i v) (Y.policy v) (Y.depth v) (Y.test v) (pos z) (S.fill z) k
      (S.pad z) i j b (users S U z k a) (S.enc z) (S.S z)
  exact average (Phase.Private.positive r z) f _ (Trials.pair D.keys (Batch.hkr μ) D.cipher
    (Batch.cpa μ))

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
