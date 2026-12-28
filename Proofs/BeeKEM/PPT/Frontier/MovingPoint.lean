module

public import Proofs.BeeKEM.PPT.Frontier.MovingTrials

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Moving

open Levels.Family (cut scale_small)
open Phase.Private (flexPlayer rawPlayer totalRaw totalFlex)
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Lottery.Retry (mean)
open Select.Meter (Actor)
open Residual (magnitude Amount)
open Layers (loss flexGain rawGain FlexBody RawBody)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h L r : Nat → Nat} {σ : Nat → Type}
    {G : Plans m q L r} {S : Setup P bits} {W : Wire P}
    {p : Inputs S W m q r} {T : Phase.Private.Tagged P bits m q σ r}
    {D : Phase.Private.Original P bits m σ r}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
variable {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {B : Nat → Phase.Private.Original P bits m σ r}

theorem flex_point (z k : Nat) :
    flexGain S (flexTests G S U) z k = flexGain S (flexPlan G pos S (U (clipped q z k))) z k := by
  simp only [Layers.flexGain, Layers.flexKeys, Layers.flexCipher, flexTests]

theorem raw_point (z k : Nat) :
    rawGain S (rawTests G S B) z k = rawGain S (rawPlan G pos S (B (clipped q z k))) z k := by
  simp only [Layers.rawGain, Layers.rawKeys, Layers.rawCipher, Layers.rawOutput, rawTests]

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
