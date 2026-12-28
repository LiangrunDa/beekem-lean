module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformRanking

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
open Residual (magnitude)

variable {d : Nat → Nat} (pos : ∀ z, 0 < d z)
    (time : ComputableInPolyTime d encUnary encUnary)

example (client : FlexClient (channel S W m) W T) :
    FlexSecure hh S T ↔ UniformSmall (magnitude
      (Family.cut q (Many.flexGap (Varying.positive q) S T fun z k x ↦
        Game.Accept k true x ∧ ¬ ∀ i : Wide.Slot (q z), Screen.Accept k i.val x →
          Online.Cuts.Full (Varying.positive q z) k i x ∧
          Online.Cuts.price (Varying.positive q z) k i x ≤ d z))) :=
  client.tail_iff box hk se ph room err pos time

example (out : PPT.Frontier.Root S W) (client : RawClient (channel S W m) q A) :
    RawSecure hh S A q ↔ UniformSmall (magnitude
      (Family.cut q (Many.rawGap (Varying.positive q) S A q fun z k x ↦
        Game.Accept k true x ∧ ¬ ∀ i : Wide.Slot (q z), Screen.Accept k i.val x →
          Online.Cuts.Full (Varying.positive q z) k i x ∧
          Online.Cuts.price (Varying.positive q z) k i x ≤ d z))) :=
  client.tail_iff box hk se out ph room err pos time

example (client : FlexClient (channel S W m) W T) (short : ∀ z, q z ≤ 6) :
    FlexSecure hh S T ↔ UniformSmall (magnitude
      (Family.cut q (Many.flexGap (Varying.positive q) S T fun z k t ↦
        ∃ i : Wide.Slot (q z), Screen.Accept k i.val t ∧ TracePlan.Unseen i t))) :=
  client.cold_iff_of_short box hk se ph room err short

example (out : PPT.Frontier.Root S W) (client : RawClient (channel S W m) q A)
    (short : ∀ z, q z ≤ 6) :
    RawSecure hh S A q ↔ UniformSmall (magnitude
      (Family.cut q (Many.rawGap (Varying.positive q) S A q fun z k t ↦
        ∃ i : Wide.Slot (q z), Screen.Accept k i.val t ∧ TracePlan.Unseen i t))) :=
  client.cold_iff_of_short box hk se out ph room err short

end BeeKEMUniformRanking
