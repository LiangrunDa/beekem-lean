module

public import Proofs.BeeKEM.PPT.Frontier.MovingPoint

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

variable (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (pl : PolyBound L) (active : Positive G)
include p hk se pl active

theorem flex_small (ok : FlexBody S W (flexTests G S U)) :
    UniformSmall (magnitude (cut q (earned G S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z))
      (fun z k a ↦ flexPlayer (U k) a.val z)))) := by
  refine scale_small (factor_poly (bounded p.size.queries) pl) (ok.small p hk se) ?_
  intro z k hp
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  let j := clipped q z k
  dsimp only [cut, earned]
  rw [flex_point, ← flex_average]
  apply congrArg mean
  funext a
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (G z j a i).flex_axis (pos z) j (S.K z) (S.e z) (S.fill z) (S.pad z) (S.S z)
    (S.consistent z) (S.independent z) (Nat.lt_succ_self _)
    (active z j (clipped_pos q z hp) (clipped_le q z k) a i) i (flexPlayer (U (clipped q z j)) a.val z)
    (S.enc z) (S.decode z) (S.parse z) (S.uniformKey z) (Actor.tagged_limit (fix (U (clipped q z j)) a.val) z)

theorem raw_small (out : Root S W) (ok : RawBody S W (rawTests G S B)) :
    UniformSmall (magnitude (cut q (earned G S (fun _ ↦ Data.unchanged)
      (fun z k a _ ↦ rawPlayer q (B k) a.val z)))) := by
  refine scale_small (factor_poly (bounded p.size.queries) pl) (ok.small p hk se out) ?_
  intro z k hp
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  let j := clipped q z k
  dsimp only [cut, earned]
  rw [raw_point, ← raw_average]
  apply congrArg mean
  funext a
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (G z j a i).raw_axis (pos z) j (S.K z) (S.e z) (S.fill z) (S.pad z) (S.S z)
    (S.consistent z) (S.independent z) (Nat.lt_succ_self _)
    (active z j (clipped_pos q z hp) (clipped_le q z k) a i) i (rawPlayer q (B (clipped q z j)) a.val z)
    (Actor.originals_limit q (fix (B (clipped q z j)) a.val) z)

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
