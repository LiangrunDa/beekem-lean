module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformAfter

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

open Cslib Turing.MultiTapeTM
open Levels.Online

variable {d : Nat → Nat}

example (client : FlexClient (channel S W m) W T) (hd : ∀ z, 0 < d z)
    (time : ComputableInPolyTime d encUnary encUnary) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (Levels.Family.cut q
      (Records.loss (r := r) S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z)
        (fun z k _ i t ↦ (Levels.Evidence.byLog (q z) (Varying.height q z) k t).optimal.keep i =
          Varying.height q z ∧ After.price (Varying.positive q z) k i t ≤ d z)))) :=
  client.after_iff box hk se room err hd time

example (client : FlexClient (channel S W m) W T) (e : Nat)
    (ok : After.OnAccept S T (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t →
      After.remaining t ≤ e * Nat.log 2 z + 2 ∨ After.edits (Varying.positive q z) k i t ≤ e ∨
        k * After.further t ≤ e ∨ (Levels.Frontier.edits t).card ≤ 2)) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (Levels.Family.cut q
      (Records.loss (r := r) S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z)
        (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t)))) :=
  client.after_simple_iff (e := e) box hk se room err ok

example (a : Machine.Program) (e : Nat)
    (ok : After.OnAccept S (Machine.tagged a (channel S W m) W q r) (fun z k _ i t ↦
      Cuts.Full (Varying.positive q z) k i t ∧ After.Simple (Varying.positive q z) k i t z e)) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  Machine.secure_of_simple box hk se room err a ok

end BeeKEMUniformAfter
