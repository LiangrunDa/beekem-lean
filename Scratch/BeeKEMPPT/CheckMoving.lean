module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformOnline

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
    (box : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError)
include box hk se ph room err

open Residual (magnitude)

variable {L : Nat → Nat} {G : Moving.Plans m q L r}

example (client : FlexClient (channel S W m) W T) (printer : Moving.Printed G) :
    FlexSecure hh S T ↔ UniformSmall
      (magnitude (Levels.Family.cut q (Records.loss S
        (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z)
        (fun z k a i t ↦ ∃ j, Levels.Online.Covers
          (((G z k a i).policy j).atLog t) (Varying.positive q z) k i t)))) :=
  client.moving_iff box hk se ph room err printer

example (out : Frontier.Root S W) (client : RawClient (channel S W m) q A)
    (printer : Moving.Printed G) :
    RawSecure hh S A q ↔ UniformSmall
      (magnitude (Levels.Family.cut q (Records.loss S
        (fun _ ↦ Data.unchanged) (fun z a _ ↦ rawPlayer q A a.val z)
        (fun z k a i t ↦ ∃ j, Levels.Online.Covers
          (((G z k a i).policy j).atLog t) (Varying.positive q z) k i t)))) :=
  client.moving_iff box hk se out ph room err printer

example (client : FlexClient (channel S W m) W T) (printer : Moving.Printed G)
    (cover : Records.Covered S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
      (fun z a ↦ flexPlayer T a.val z) (Moving.available G)) :
    FlexSecure hh S T :=
  client.secure_of_online box hk se ph room err printer cover

example (out : Frontier.Root S W) (client : RawClient (channel S W m) q A)
    (printer : Moving.Printed G) (cover : Records.Covered S
      (fun _ ↦ Data.unchanged) (fun z a _ ↦ rawPlayer q A a.val z) (Moving.available G)) :
    RawSecure hh S A q :=
  client.secure_of_online box hk se out ph room err printer cover

end BeeKEMUniformOnline
