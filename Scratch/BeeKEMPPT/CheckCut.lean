module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformCut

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

open Levels.Family.Disclosure.Reads
open Oracle.RandomBits (clipped)
open Residual (magnitude)

open Phase.Private.Window.Sampler.Bucket (half)

omit box hk se ph room err
  [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
  [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
  [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in
example {B : Nat → Phase.Private.Original P bits m σ r}
    (act : RawControl (channel S W m) q B) (c : Bool) :
    RawControl (channel S W m) q (CutTape.raw S q c B) :=
  act.cut p c

omit box hk se ph room err
  [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
  [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
  [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in
example {U : Nat → Tagged P bits m q σ r}
    (act : FlexControl (channel S W m) W U) (c : Bool) :
    FlexControl (channel S W m) W (CutTape.flex S c U) :=
  act.cut p c

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A)
    (e j f g : Nat) :
    RawBound hh S A q (magnitude fun z k ↦ (half (q z) : ℝ) *
      (CutTape.rawLoss e j f g S A q true z k - CutTape.rawLoss e j f g S A q false z k)) :=
  act.cut_bound box hk se out ph room err e j f g

example (act : FlexClient (channel S W m) W T) (e j f g : Nat) :
    FlexBound hh S T (magnitude fun z k ↦ (half (q z) : ℝ) *
      (CutTape.flexLoss e j f g S T true z k - CutTape.flexLoss e j f g S T false z k)) :=
  act.cut_bound box hk se ph room err e j f g

end BeeKEMUniformCut
