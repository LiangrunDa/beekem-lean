module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformDisclosure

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

open Levels.Family.Disclosure

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A) :
    RawSecure hh S A q ↔ ∀ n, ∃ e j, Accuracy n (magnitude fun z k ↦
      ∑ d ∈ Finset.range (q z+1), ∑ i ∈ Finset.range (clipped q z k),
        step (Pieces.rawRestored e j S A q) z (clipped q z k) d i) :=
  act.restore_iff box hk se out ph room err

example (act : FlexClient (channel S W m) W T) :
    FlexSecure hh S T ↔ ∀ n, ∃ e j, Accuracy n (magnitude fun z k ↦
      ∑ d ∈ Finset.range (q z+1), ∑ i ∈ Finset.range (clipped q z k),
        step (Pieces.flexRestored e j S T) z (clipped q z k) d i) :=
  act.restore_iff box hk se ph room err

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A) {e j : Nat}
    (small : ∀ w : Levels.Family.Pinned.Schedule q, ∀ t : Index w,
      Negligible fun z ↦ ENNReal.ofReal
        |step (Pieces.rawRestored e j S A q) z (w.win z) (t z).1.val (t z).2.val|) :
    RawSecure hh S A q :=
  act.secure_of_steps (e := e) (j := j) box hk se out ph room err small

example (act : FlexClient (channel S W m) W T) {e j : Nat}
    (small : ∀ w : Levels.Family.Pinned.Schedule q, ∀ t : Index w,
      Negligible fun z ↦ ENNReal.ofReal
        |step (Pieces.flexRestored e j S T) z (w.win z) (t z).1.val (t z).2.val|) :
    FlexSecure hh S T :=
  act.secure_of_steps (e := e) (j := j) box hk se ph room err small

end BeeKEMUniformDisclosure
