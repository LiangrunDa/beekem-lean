module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformHeight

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
include room err

omit [∀ z, MeasurableSingletonClass (P z).DK] in
example (pm : PolyBound m) (pq : PolyBound q) : FlexReliable S hh T :=
  HeightGuard.flex S hh T pm pq room err

include box hk se

example (out : Root S W) (client : RawClient (channel S W m) q A) : RawSecure hh S A q :=
  RawClient.secure_height box hk se out room err client

example (out : Root S W) (a : Machine.Program) :
    RawSecure hh S (Machine.raw a (channel S W m) r) q :=
  Machine.raw_height box hk se out room err a

example (a : Machine.Program) :
    ∃ t : Proofs.BeeKEM.Security.PPT.Test, Cslib.Crypto.IsPPTTest t ∧
      Gauge.Exact p (Machine.tagged a (channel S W m) W q r) t ∧
      (FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
        Cslib.Crypto.Negligible (Gauge.score p t)) :=
  Machine.flex_height box hk se room err a

end BeeKEMUniformHeight
