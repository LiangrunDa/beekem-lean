module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformPublicFilter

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

private def leftOut (m q : Nat → Nat) (e : Nat) : Levels.Family.PublicEvent m :=
  fun z k t ↦ Game.Accept k true t ∧
    ¬ (Common.clear (q z) (Common.all (m z)) k t = true ∧
        2^(FairRows.forced (q z) k t).card ≤ (z+1)^e)

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A) (e : Nat) :
    RawBound hh S A q (magnitude fun z k ↦
      Many.rawGap (Varying.positive q) S A q (leftOut m q e) z (clipped q z k)) :=
  act.denied_bound box hk se out ph room err (FairRows.base_pos e) (FairRows.base_time e)

example (act : FlexClient (channel S W m) W T) (e : Nat) :
    FlexBound hh S T (magnitude fun z k ↦
      Many.flexGap (Varying.positive q) S T (leftOut m q e) z (clipped q z k)) :=
  act.denied_bound box hk se ph room err (FairRows.base_pos e) (FairRows.base_time e)

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A) :
    (UniformSmall (rawKI S hh A q) ∧ RawReliable S hh A q ∧ UniformSmall (rawExcess S hh A q)) ↔
      ∀ i, ∃ e, Accuracy i (magnitude fun z k ↦
        Many.rawGap (Varying.positive q) S A q (leftOut m q e) z (clipped q z k)) :=
  act.denied_accuracy box hk se out ph room err

example (act : FlexClient (channel S W m) W T) :
    (UniformSmall (flexKI S hh T) ∧ FlexReliable S hh T ∧ UniformSmall (flexExcess S hh T)) ↔
      ∀ i, ∃ e, Accuracy i (magnitude fun z k ↦
        Many.flexGap (Varying.positive q) S T (leftOut m q e) z (clipped q z k)) :=
  act.denied_accuracy box hk se ph room err

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A)
    (e : Nat) (short : ∃ l, ∀ z ≥ l, q z ≤ e * Nat.log 2 z) :
    RawSecure hh S A q ↔ UniformSmall (magnitude (rawOutside S A q)) :=
  act.secure_iff_of_log box hk se out ph room err short

example (act : FlexClient (channel S W m) W T)
    (e : Nat) (short : ∃ l, ∀ z ≥ l, q z ≤ e * Nat.log 2 z) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (flexOutside S T)) :=
  act.secure_iff_of_log box hk se ph room err short

end BeeKEMUniformPublicFilter
