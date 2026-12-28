module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformTraining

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

open Cslib Turing.MultiTapeTM
open Levels Levels.Family Levels.Family.Disclosure.Reads

example (client : FlexClient (channel S W m) W T)
    (N : Nat → Nat) (time : ComputableInPolyTime N encUnary encUnary) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude
      (Training.residual S true (Training.flexActors (fun _ ↦ T)) N)) :=
  client.sample_iff box hk se ph room err time

example (client : FlexClient (channel S W m) W T)
    (pack : Training.Packed S true (Training.flexActors (fun _ ↦ T))) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (Family.cut q
      (Many.flexGap (Varying.positive q) S T (fun z k x ↦ Game.Accept k true x ∧
        ¬ ∀ i : Wide.Slot (q z), Screen.Accept k i.val x →
          Online.Cuts.Full (Varying.positive q z) k i x)))) :=
  client.invalid_iff box hk se ph room err pack

example (client : FlexClient (channel S W m) W T)
    (pack : Training.Packed S true (Training.flexActors (fun _ ↦ T)))
    (full : Training.Filled S true (Training.flexActors (fun _ ↦ T))) :
    FlexSecure hh S T :=
  client.secure_of_packed box hk se ph room err pack full

variable (out : Root S W)
include out

example (client : RawClient (channel S W m) q A)
    (pack : Training.Packed S false (Training.rawActors q (fun _ ↦ A))) :
    RawSecure hh S A q ↔ UniformSmall (Residual.magnitude (Family.cut q
      (Many.rawGap (Varying.positive q) S A q (fun z k x ↦ Game.Accept k true x ∧
        ¬ ∀ i : Wide.Slot (q z), Screen.Accept k i.val x →
          Online.Cuts.Full (Varying.positive q z) k i x)))) :=
  client.invalid_iff box hk se out ph room err pack

example (client : RawClient (channel S W m) q A)
    (pack : Training.Packed S false (Training.rawActors q (fun _ ↦ A)))
    (full : Training.Filled S false (Training.rawActors q (fun _ ↦ A))) :
    RawSecure hh S A q :=
  client.secure_of_packed box hk se out ph room err pack full

end BeeKEMUniformTraining
