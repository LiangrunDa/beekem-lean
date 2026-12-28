module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformOpening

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

variable {s L : Nat → Nat} {Y : Porch.Survey P m q r s}
    {G : Moving.Plans m q L (Extra.width r s)}

example (client : FlexClient (channel S W m) W T) (u : Porch.Efficient S W Y)
    (v : Moving.Printed G) (safe : Porch.Safe Y G) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (Levels.Family.cut q
      (Intake.missed S (Porch.projected S Y) G (fun _ ↦ T)))) :=
  client.survey_iff box hk se room err u v safe

example (client : FlexClient (channel S W m) W T) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (Levels.Family.cut q
      (Records.loss S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z) (Porch.opened m q r)))) :=
  client.opening_iff box hk se room err

example (a : Machine.Program)
    (ok : Records.Covered S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
      (fun z j ↦ flexPlayer (Machine.tagged a (channel S W m) W q r) j.val z) (Porch.opened m q r)) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  Machine.secure_of_opening box hk se room err a ok

end BeeKEMUniformOpening
