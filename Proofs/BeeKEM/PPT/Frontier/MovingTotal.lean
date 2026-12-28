module

public import Proofs.BeeKEM.PPT.Frontier.MovingDiff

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

open Phase.Learning.BatchFit.Prune.Filtered (mean_subtract)

noncomputable def overall (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (H z)) (bits z))
    (X : ∀ z, Nat → Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z)) :
    Amount :=
  fun z k ↦ mean fun a ↦
    let A := X z (clipped q z k) a
    let d := generate (m z) (q z) (H z) (pos z) (S.K z) (S.e z)
    diff (fun b ↦ (law (draws (S.S z) (m z) (q z) (H z)) (uniform (bits z))).real
      (d.derivedEvent (f z) (fun x ↦ A (Derived.tags x)) k b))

noncomputable def excluded (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (H z)) (bits z))
    (X : ∀ z, Nat → Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z))
    (C : Records.Criteria m q r) : Amount :=
  fun z k ↦ Records.loss S f (fun y ↦ X y (clipped q z k)) C z k

theorem total_diff (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (H z)) (bits z))
    (X : ∀ z, Nat → Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z))
    (lim : ∀ z k a tags, Game.QueryBound (X z k a tags) (q z+1))
    (C : Records.Criteria m q r) (z k : Nat) :
    overall S f X z k - excluded S f X C z k = slices S f X C z k :=
  letI : Countable (P z).SK := (S.e z).injective.countable
  letI : Countable (P z).DK := (S.key z).injective.countable
  let d := generate (m z) (q z) (H z) (pos z) (S.K z) (S.e z)
  let X₀ := X z (clipped q z k)
  show mean (fun a ↦ diff (fun b ↦
      (law (draws (S.S z) (m z) (q z) (H z)) (uniform (bits z))).real
        (d.derivedEvent (f z) (fun x ↦ X₀ a (Derived.tags x)) k b))) -
    mean (fun a ↦ ∑ i, diff (Groups.publicMiss (pos z) (S.K z) (S.e z)
      (f z) k (X₀ a) i (S.S z) (C z k a i))) = _ from
  (mean_subtract _ _).trans (congrArg mean (funext fun a ↦
    let eq := Screen.sum d (f z) (fun x ↦ X₀ a (Derived.tags x)) k
      (draws (S.S z) (m z) (q z) (H z)) (fun _ ↦ lim z (clipped q z k) a _)
    (congrArg (fun n : ℝ ↦ n - ∑ i, diff (Groups.publicMiss (pos z) (S.K z) (S.e z)
      (f z) k (X₀ a) i (S.S z) (C z k a i))) eq).trans (by rw [Finset.sum_sub_distrib])))

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
