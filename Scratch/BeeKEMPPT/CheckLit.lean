module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformHistory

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

open Levels Levels.Family Levels.Family.Disclosure.Reads
open Cslib Turing.MultiTapeTM
open HistoryClient
open Residual (magnitude)

variable {d : Nat → Nat}

example (client : FlexClient (channel S W m) W T) (pos : ∀ z, 0 < d z)
    (time : ComputableInPolyTime d encUnary encUnary) :
    FlexSecure hh S T ↔ UniformSmall (magnitude
      (fun z k ↦ flexSteps S T z k + flexRest S T d z k)) :=
  client.history_iff box hk se ph room err pos time

example (client : FlexClient (channel S W m) W T) (few : ∀ᶠ z in Filter.atTop, q z ≤ 8) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (flexSteps S T)) :=
  client.secret_iff_of_nine box hk se ph room err few

example (client : FlexClient (channel S W m) W T) (ok : VisibleRoute.Secret.FlexStable S.fill T)
    (few : ∀ᶠ z in Filter.atTop, q z ≤ 8) : FlexSecure hh S T :=
  client.secure_of_nine box hk se ph room err ok few

variable (root : Root S W)
include root

example (client : RawClient (channel S W m) q A) (pos : ∀ z, 0 < d z)
    (time : ComputableInPolyTime d encUnary encUnary) :
    RawSecure hh S A q ↔ UniformSmall (magnitude
      (fun z k ↦ rawSteps S A q z k + rawRest S A q d z k)) :=
  client.history_iff box hk se root ph room err pos time

example (client : RawClient (channel S W m) q A) (few : ∀ᶠ z in Filter.atTop, q z ≤ 8) :
    RawSecure hh S A q ↔ UniformSmall (magnitude (rawSteps S A q)) :=
  client.secret_iff_of_nine box hk se root ph room err few

example (client : RawClient (channel S W m) q A) (ok : VisibleRoute.Secret.RawStable S.fill q A)
    (few : ∀ᶠ z in Filter.atTop, q z ≤ 8) : RawSecure hh S A q :=
  client.secure_of_nine box hk se root ph room err ok few

end BeeKEMUniformHistory
