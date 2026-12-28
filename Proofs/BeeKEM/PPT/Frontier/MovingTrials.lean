module

public import Proofs.BeeKEM.PPT.Frontier.MovingAverage
public import Proofs.BeeKEM.PPT.Frontier.MovingAxis
public import Proofs.BeeKEM.PPT.Frontier.MovingPrint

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

def flexTests (G : Plans m q L r) (S : Setup P bits) (U : Nat → Phase.Private.Tagged P bits m q σ r) :
    FlexSheets P bits m q H (rowCount q (size L H) r) :=
  fun z k ↦ flexPlan G pos S (U (clipped q z k)) z k

def rawTests (G : Plans m q L r) (S : Setup P bits) (B : Nat → Phase.Private.Original P bits m σ r) :
    RawSheets P bits m q H (rowCount q (size L H) r) :=
  fun z k ↦ rawPlan G pos S (B (clipped q z k)) z k

noncomputable def earned (G : Plans m q L r) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (H z)) (bits z))
    (X : ∀ z, Nat → Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z)) :
    Amount := fun z k ↦ mean fun a ↦
      ∑ i, diff ((G z k a i).axis (pos z) k i (S.K z) (S.e z) (f z) (X z (clipped q z k) a) (S.S z))

theorem factor_poly (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (fun z ↦ loss (q z) (size L H z) (H z)) :=
  let ph := Varying.poly_height pq
  Layers.loss_poly pq (pl.mul (ph.add (PolyBound.const 1))) ph

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
