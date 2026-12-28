module

public import Proofs.BeeKEM.PPT.Frontier.MovingCompare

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

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_overall (S : Setup P bits) (B : Nat → Phase.Private.Original P bits m σ r)
    (z k : Nat) :
    overall (q := q) (r := r) S (fun _ ↦ Data.unchanged)
      (fun z k a _ ↦ rawPlayer q (B k) a.val z) z k =
      totalRaw m q H pos S (B (clipped q z k)) z k :=
  congrArg mean (funext fun i ↦ congrArg diff (funext fun c ↦
    (by
      simp only [Data.derivedEvent, Data.original]
      rfl)))

theorem raw_total (S : Setup P bits) (B : Nat → Phase.Private.Original P bits m σ r) :
    cut q (overall (q := q) (r := r) S (fun _ ↦ Data.unchanged)
      (fun z k a _ ↦ rawPlayer q (B k) a.val z)) =
    fun z k ↦ totalRaw m q H pos S (B (clipped q z k)) z k :=
  funext fun z ↦ funext fun k ↦
    let j := clipped q z k
    let twice : clipped q z j = j := min_eq_left (clipped_le q z k)
    (raw_overall (q := q) S B z j).trans
      ((congrArg (fun l ↦ totalRaw m q H pos S (B l) z j) twice).trans
        (EndClient.raw_clip pos S (B j) q z k).symm)

theorem flex_total (S : Setup P bits) (U : Nat → Phase.Private.Tagged P bits m q σ r) :
    cut q (overall (r := r) S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
      (fun z k a ↦ flexPlayer (U k) a.val z)) =
    fun z k ↦ totalFlex pos S (U (clipped q z k)) z k :=
  funext fun z ↦ funext fun k ↦
    let j := clipped q z k
    let twice : clipped q z j = j := min_eq_left (clipped_le q z k)
    (congrArg (fun l ↦ totalFlex pos S (U l) z j) twice).trans
      (EndClient.flex_clip pos S (U j) z k).symm

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
