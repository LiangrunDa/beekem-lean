module
import Proofs.BeeKEM.PPT.Frontier.ClientMirror
section BeeKEMUniformPrograms

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Proofs.BeeKEM.Security.PPT
open Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.PPT.Frontier.Fields
open Turing.MultiTapeTM (ComputableInPolyTime encUnary)
open Live Live.Wide Live.Wide.Select Levels
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q h r L w : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Phase.Private.Original P bits m σ r} {T : Tagged P bits m q σ r}
    {H : Book m q L w}

example (box : Boxes p) (act : RawClient (channel S W m) q A) (rows : Inspect.RowsCode r H)
    (mode : Bool) : RawProtocol p H (fun _ ↦ A) mode :=
  act.simulate box rows mode

example (box : Boxes p) (act : FlexClient (channel S W m) W T) (rows : Inspect.RowsCode r H)
    (mode : Bool) : FlexProtocol p H (fun _ ↦ T) mode :=
  act.simulate box rows mode

example (box : Boxes p) (act : RawClient (channel S W m) q A) (d : Nat) (mode : Bool) :
    RawProtocol p (mirrorBook m q d) (Last.plainOnly q A) mode :=
  act.simulate_last_mirror box d mode

example (box : Boxes p) (act : FlexClient (channel S W m) W T) (d : Nat) (mode : Bool) :
    FlexProtocol p (mirrorBook m q d) (Last.tagOnly T) mode :=
  act.simulate_last_mirror box d mode

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (box : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
include box hk se

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A)
    (rows : Inspect.RowsCode r H)
    (time : ComputableInPolyTime L encUnary encUnary) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S A)
      (H.residual (Varying.positive q) S (fun _ ↦ Data.unchanged) r
        (fun _ j z _ ↦ rawPlayer q A j z)) :=
  act.balance box hk se out rows time

example (act : FlexClient (channel S W m) W T) (rows : Inspect.RowsCode r H)
    (time : ComputableInPolyTime L encUnary encUnary) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (H.residual (Varying.positive q) S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
        (fun _ ↦ flexPlayer T)) :=
  act.balance box hk se rows time

variable {hh : ∀ z, 0 < h z}
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (err : Negligible S.honestError)
include ph room err

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A)
    (only : ∀ z i, Redact.PublicOnly (fix A i z) (q z+1)) :
    UniformSmall (rawKI S hh A q) ∧ RawReliable S hh A q ∧ UniformSmall (rawExcess S hh A q) :=
  act.secure_of_public box hk se out ph room err only

example (act : FlexClient (channel S W m) W T)
    (only : ∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1)) :
    UniformSmall (flexKI S hh T) ∧ FlexReliable S hh T ∧ UniformSmall (flexExcess S hh T) :=
  act.secure_of_public box hk se ph room err only

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A)
    (logs : Notified (q := q) (Varying.positive q) S (fun _ ↦ Data.unchanged)
      (fun _ j z _ ↦ rawPlayer q A j z)) :
    RawSecure hh S A q :=
  act.secure_of_notified box hk se out ph room err logs

example (act : FlexClient (channel S W m) W T) (d : Nat)
    (logs : Tested (q := q) d (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (fun _ ↦ flexPlayer T)) :
    FlexSecure hh S T :=
  act.secure_of_tested box hk se ph room err d logs

end BeeKEMUniformPrograms
