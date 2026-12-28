module

public import Proofs.BeeKEM.PPT.Frontier.LayerJoin
public import Proofs.BeeKEM.PPT.Frontier.EndGap

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Meter (Place source)
open Live.Wide.Select.Levels.Meter
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open scoped ENNReal
open Cslib Turing.MultiTapeTM ComputableInPolyTime

namespace Layers

variable {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits}
    {W : Wire P}
local notation "H" => Varying.height q
local notation "N" => sizes m q (Varying.height q)

open Oracle.RandomBits (clipped)
open Levels.Family (scale_small cut)
open Phase.Private (totalFlex totalRaw)
variable {σ : Nat → Type} {G : Plans m q (Varying.height q) L r}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem FlexBody.close {T : Phase.Private.Tagged P bits m q σ r}
    (ok : FlexBody S W (flexPlan G (Varying.positive q) S T)) (p : Inputs S W m q r)
    (hk : HKR S W) (se : SingleCPA S W) (pl : PolyBound L) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (cut q (flexOmit G (Varying.positive q) S T)) := by
  have pq := bounded p.size.queries
  refine scale_small (loss_poly pq pl (Varying.poly_height pq)) (ok.small p hk se) ?_
  intro z k _
  rw [EndClient.flex_clip (Varying.positive q) S T z k]
  exact flex_difference G (Varying.positive q) S (fun _ ↦ Nat.lt_succ_self _) T
    z (clipped q z k)

theorem RawBody.close {A : Phase.Private.Original P bits m σ r}
    (ok : RawBody S W (rawPlan G (Varying.positive q) S A)) (p : Inputs S W m q r)
    (hk : HKR S W) (se : SingleCPA S W) (out : Root S W) (pl : PolyBound L) :
    Residual.Close (totalRaw m q H (Varying.positive q) S A)
      (cut q (rawOmit G (Varying.positive q) S A)) := by
  have pq := bounded p.size.queries
  refine scale_small (loss_poly pq pl (Varying.poly_height pq)) (ok.small p hk se out) ?_
  intro z k _
  rw [EndClient.raw_clip (Varying.positive q) S A q z k]
  exact raw_difference G (Varying.positive q) S (fun _ ↦ Nat.lt_succ_self _) A
    z (clipped q z k)

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
