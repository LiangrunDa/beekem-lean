module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformPolar

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Proofs.BeeKEM.Security.PPT
open Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.PPT.Frontier.Fields
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Phase.Private.Original P bits m σ r} {T : Tagged P bits m q σ r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z}
    (box : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError)
include box hk se room err

open Levels.Online Classical Batch.Path

example (client : FlexClient (channel S W m) W T) (d : Nat) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (fun z k ↦
      let w := Oracle.RandomBits.clipped q z k
      Lottery.Retry.mean fun a : Fin (Phase.Private.count r z) ↦
        ∑ B ∈ (Finset.range (q z + 1)).powerset,
          ∑ J ∈ B.powerset, (-1 : ℝ) ^ (B.card - J.card) *
            Polar.ballot S T z w a (fun i t ↦ B.card ≤ d → ¬Polar.high m q z w B i t) J)) :=
  client.order_iff box hk se room err d

example (a : Machine.Program) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
      ∀ e, ∃ d, Accuracy e (Residual.magnitude
        (Polar.rest S (Machine.tagged a (channel S W m) W q r) d)) :=
  Machine.orders_iff box hk se room err a

end BeeKEMUniformPolar
