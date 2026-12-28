module

public import Proofs.BeeKEM.PPT.Frontier.Simulator

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

include b hk se ph room small

theorem FlexClient.secure_of_public (client : FlexClient (channel S W m) W T)
    (only : ∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1)) :
    FlexSecure hh S T :=
  security_tagged b hk se ph room small
    (.publicOnly only (client.simulate_view b (Inspect.single m q r) false))

theorem FlexClient.secure_of_notified (client : FlexClient (channel S W m) W T)
    (logs : Notified (q := q) (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (fun _ ↦ flexPlayer T)) :
    FlexSecure hh S T :=
  security_tagged b hk se ph room small
    (.checkpoint logs (client.simulate b (Inspect.checkpoint m q r) false))

theorem FlexClient.secure_of_residual (client : FlexClient (channel S W m) W T)
    (rows : Inspect.RowsCode r H) (time : ComputableInPolyTime L encUnary encUnary)
    (missing : UniformSmall (magnitude (H.residual (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun _ ↦ flexPlayer T)))) :
    FlexSecure hh S T :=
  security_tagged b hk se ph room small
    (.direct H time (client.simulate b rows false) missing)

theorem FlexClient.secure_of_mostly (client : FlexClient (channel S W m) W T)
    (rows : Inspect.RowsCode r H) (time : ComputableInPolyTime L encUnary encUnary)
    (test : H.FlexMostly (Varying.positive q) S r T) :
    FlexSecure hh S T :=
  security_tagged b hk se ph room small
    (.ideal H time (client.simulate_last b rows) test)

include out

theorem RawClient.secure_of_public (client : RawClient (channel S W m) q D)
    (only : ∀ z i, Redact.PublicOnly (fix D i z) (q z+1)) :
    RawSecure hh S D q :=
  security_original b hk se out ph room small
    (.publicOnly only (client.simulate_view b (Inspect.single m q r) false))

theorem RawClient.secure_of_notified (client : RawClient (channel S W m) q D)
    (logs : Notified (q := q) (Varying.positive q) S
      (fun _ ↦ Data.unchanged) (fun _ j z _ ↦ rawPlayer q D j z)) :
    RawSecure hh S D q :=
  security_original b hk se out ph room small
    (.checkpoint logs (client.simulate b (Inspect.checkpoint m q r) false))

theorem RawClient.secure_of_residual (client : RawClient (channel S W m) q D)
    (rows : Inspect.RowsCode r H) (time : ComputableInPolyTime L encUnary encUnary)
    (missing : UniformSmall (magnitude (H.residual (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun _ j z _ ↦ rawPlayer q D j z)))) :
    RawSecure hh S D q :=
  security_original b hk se out ph room small
    (.direct H time (client.simulate b rows false) missing)

theorem RawClient.secure_of_mostly (client : RawClient (channel S W m) q D)
    (rows : Inspect.RowsCode r H) (time : ComputableInPolyTime L encUnary encUnary)
    (test : H.RawMostly (Varying.positive q) S r D) :
    RawSecure hh S D q :=
  security_original b hk se out ph room small
    (.ideal H time (client.simulate_last b rows) test)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
