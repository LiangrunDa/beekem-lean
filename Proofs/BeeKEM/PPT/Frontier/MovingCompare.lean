module

public import Proofs.BeeKEM.PPT.Frontier.MovingTotal
public import Proofs.BeeKEM.PPT.Frontier.MovingUniform
public import Proofs.BeeKEM.PPT.Frontier.MovingEarned
public import Proofs.BeeKEM.PPT.Frontier.MovingBook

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
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
variable {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {B : Nat → Phase.Private.Original P bits m σ r}

theorem compare_auto (p : Inputs S W m q r) (hk : HKR S W)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (H z)) (bits z))
    (X : ∀ z, Nat → Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z))
    (lim : ∀ z k a tags, Game.QueryBound (X z k a tags) (q z+1))
    (small : UniformSmall (magnitude (cut q (earned (auto G) S f X)))) :
    Residual.Close (cut q (overall S f X)) (cut q (excluded S f X (available G))) :=
  let eq : (fun z k ↦ cut q (overall S f X) z k - cut q (excluded S f X (available G)) z k) =
      cut q (slices S f X (available G)) :=
    funext fun z ↦ funext fun k ↦ total_diff S f X lim (available G) z (clipped q z k)
  let near := comparison (C := available G) p hk f X lim (auto_sound G)
    (fun z k _ _ ↦ auto_iff G z k)
  Eq.mpr (congrArg (fun x ↦ UniformSmall (magnitude x)) eq) (near.transfer small)

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
include b hk se

theorem flex_compare (client : FlexControl (channel S W m) W U) (u : Printed G) :
    Residual.Close
      (cut q (overall S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z k a ↦ flexPlayer (U k) a.val z) (r := r)))
      (cut q (excluded S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z k a ↦ flexPlayer (U k) a.val z) (available G))) :=
  let print := auto_print p u
  compare_auto p hk _ _ (fun z k a ↦ Actor.tagged_limit (fix (U k) a.val) z)
    (flex_small (p := p) hk se (bounded print.count) (auto_sound G).positive (flex_body b print client))

include out in
theorem raw_compare (client : RawControl (channel S W m) q B) (u : Printed G) :
    Residual.Close
      (cut q (overall (q := q) (r := r) S (fun _ ↦ Data.unchanged)
        (fun z k a _ ↦ rawPlayer q (B k) a.val z)))
      (cut q (excluded S (fun _ ↦ Data.unchanged)
        (fun z k a _ ↦ rawPlayer q (B k) a.val z) (available G))) :=
  let print := auto_print p u
  compare_auto p hk _ _ (fun z k a _ ↦ Actor.originals_limit q (fix (B k) a.val) z)
    (raw_small (p := p) hk se (bounded print.count) (auto_sound G).positive out (raw_body b print client))

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
