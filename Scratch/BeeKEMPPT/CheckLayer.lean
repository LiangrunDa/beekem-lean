module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformLayers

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
include box hk se

open Layers
open Residual (magnitude)
variable {L : Nat → Nat} {G : Layers.Plans m q (Varying.height q) L r}

example (client : FlexClient (channel S W m) W T) (u : Printed G) :
    UniformSmall (flexKI S (Varying.positive q) T) ↔
      UniformSmall (magnitude (Levels.Family.cut q (flexOmit G (Varying.positive q) S T))) :=
  client.layer_iff box hk se u

example (out : Frontier.Root S W) (client : RawClient (channel S W m) q A) (u : Printed G) :
    UniformSmall (rawKI S (Varying.positive q) A q) ↔
      UniformSmall (magnitude (Levels.Family.cut q (rawOmit G (Varying.positive q) S A))) :=
  client.layer_iff box hk se out u

include ph room err

example (client : FlexClient (channel S W m) W T)
    (ok : ∀ z k, 1 ≤ k → k ≤ q z + 2 →
      ∀ (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)),
        Layers.Either (Varying.positive q z) (S.K z) (S.e z)
          (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T a.val z) i (S.S z)) :
    FlexSecure hh S T :=
  client.secure_of_either box hk se ph room err ok

example (out : Frontier.Root S W) (client : RawClient (channel S W m) q A)
    (ok : ∀ z k, 1 ≤ k → k ≤ q z + 2 →
      ∀ (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)),
        Layers.Either (Varying.positive q z) (S.K z) (S.e z)
          Data.unchanged k (fun _ ↦ rawPlayer q A a.val z) i (S.S z)) :
    RawSecure hh S A q :=
  client.secure_of_either box hk se out ph room err ok

end BeeKEMUniformLayers
