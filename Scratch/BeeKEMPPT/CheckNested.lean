module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformPerTarget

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

open Levels.Survives.Focus (atSlot)
open Phase.Traffic

private def someMiss (m q : Nat → Nat) (e j : Nat) : Levels.Family.PublicEvent m :=
  fun z k t ↦ Game.Accept k true t ∧ ¬ ∀ i : Wide.Slot (q z),
    Bands.Mirror.Test e (q z) k (atSlot i t) ∨
      FairRows.Fits (q z) k ((z+1)^j) (atSlot i t)

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A) (e j : Nat) :
    RawBound hh S A q (magnitude fun z k ↦
      Many.rawGap (Varying.positive q) S A q (someMiss m q e j) z (clipped q z k)) :=
  act.miss_bound box hk se out ph room err e j

example (act : FlexClient (channel S W m) W T) (e j : Nat) :
    FlexBound hh S T (magnitude fun z k ↦
      Many.flexGap (Varying.positive q) S T (someMiss m q e j) z (clipped q z k)) :=
  act.miss_bound box hk se ph room err e j

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A) :
    RawSecure hh S A q ↔ ∀ n, ∃ e j, Accuracy n (magnitude fun z k ↦
      Many.rawGap (Varying.positive q) S A q (someMiss m q e j) z (clipped q z k)) :=
  act.miss_iff box hk se out ph room err

example (act : FlexClient (channel S W m) W T) :
    FlexSecure hh S T ↔ ∀ n, ∃ e j, Accuracy n (magnitude fun z k ↦
      Many.flexGap (Varying.positive q) S T (someMiss m q e j) z (clipped q z k)) :=
  act.miss_iff box hk se ph room err

end BeeKEMUniformPerTarget
