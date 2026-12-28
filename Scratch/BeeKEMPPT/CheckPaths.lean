module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformPaths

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

open Paths Training

example (a : FlexClient (channel S W m) W T)
    (names : Rosters S true (flexActors (fun _ ↦ T)) false) : FlexSecure hh S T :=
  a.secure_of_rosters box hk se ph room err names

example (a : FlexClient (channel S W m) W T)
    (names : Rosters S true (flexActors (fun _ ↦ T)) true)
    (equal : ∀ᶠ z in Filter.atTop, TaggedBalance S.fill T z) : FlexSecure hh S T :=
  a.secure_of_balance box hk se ph room err names equal

example (a : FlexClient (channel S W m) W T) (few : ∀ᶠ z in Filter.atTop, q z ≤ 8)
    (close : SmallBias (TaggedActions S.fill T)) : FlexSecure hh S T :=
  a.secure_of_actions_nine box hk se ph room err few close

example (out : Root S W) (a : RawClient (channel S W m) q A)
    (names : Rosters S false (rawActors q (fun _ ↦ A)) false) : RawSecure hh S A q :=
  a.secure_of_rosters box hk se out ph room err names

example (out : Root S W) (a : RawClient (channel S W m) q A)
    (names : Rosters S false (rawActors q (fun _ ↦ A)) true)
    (equal : ∀ᶠ z in Filter.atTop, PlainBalance S.fill A q z) : RawSecure hh S A q :=
  a.secure_of_balance box hk se out ph room err names equal

example (out : Root S W) (a : RawClient (channel S W m) q A)
    (few : ∀ᶠ z in Filter.atTop, q z ≤ 8)
    (close : SmallBias (PlainActions S.fill A q)) : RawSecure hh S A q :=
  a.secure_of_actions_nine box hk se out ph room err few close

end BeeKEMUniformPaths
