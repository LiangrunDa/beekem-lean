module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformIntervals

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

open Levels.Online

example (a : Machine.Program) (d : Nat) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
      UniformSmall (Residual.magnitude (After.missed S (Machine.tagged a (channel S W m) W q r)
        (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t ∧
          Levels.RunBook.price (Varying.positive q z) k i t ≤ d))) :=
  Machine.interval_iff box hk se room err a d

example (client : FlexClient (channel S W m) W T) (d : Nat)
    (ok : After.OnAccept S T (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t ∧
      ((Scan.leaks t.log).toFinset.image
        (fun v ↦ (v.1, Timing.counter t.log v.2 v.1))).card ≤ d)) : FlexSecure hh S T :=
  client.secure_of_counters box hk se room err ok

example (a : Machine.Program) (d : Nat)
    (ok : After.OnAccept S (Machine.tagged a (channel S W m) W q r)
      (fun _ k _ i t ↦ Levels.TracePlan.LocalPeers i t ∧
        Disjoint (Levels.TracePlan.roster i t).toLeft (Levels.LeafChoice.blocked k t) ∧
        (Levels.LeafChoice.exposed t).card ≤ d)) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  Machine.secure_of_peers box hk se room err a ok

end BeeKEMUniformIntervals
