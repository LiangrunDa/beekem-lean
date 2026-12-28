module

public import Proofs.BeeKEM.PPT.Frontier.Balance
public import Proofs.BeeKEM.PPT.Frontier.InspectMirror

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

variable (b : Boxes p)

include b in
theorem RawClient.simulate_mirror (client : RawClient (channel S W m) q D)
    (d : Nat) (c : Bool) : RawProtocol p (mirrorBook m q d) (fun _ ↦ D) c := by
  obtain ⟨u,host⟩ := Host.raw p b
  exact client.protocol channel_standard host (Inspect.raw_mirror p d c)

include b in
theorem RawClient.simulate_last_mirror (client : RawClient (channel S W m) q D)
    (d : Nat) (c : Bool) : RawProtocol p (mirrorBook m q d)
      (Last.plainOnly q D) c := by
  obtain ⟨u,host⟩ := Host.raw p b
  exact (client.last p).protocol channel_standard host (Inspect.raw_mirror p d c)

include b in
theorem FlexClient.simulate_mirror (client : FlexClient (channel S W m) W T)
    (d : Nat) (c : Bool) : FlexProtocol p (mirrorBook m q d) (fun _ ↦ T) c := by
  obtain ⟨u,host⟩ := Host.flexible p b
  exact client.protocol channel_standard host (Inspect.flex_mirror p d c)

include b in
theorem FlexClient.simulate_last_mirror (client : FlexClient (channel S W m) W T)
    (d : Nat) (c : Bool) : FlexProtocol p (mirrorBook m q d)
      (Last.tagOnly T) c := by
  obtain ⟨u,host⟩ := Host.flexible p b
  exact (client.last p).protocol channel_standard host (Inspect.flex_mirror p d c)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

include b hk se out ph room small in
theorem RawClient.secure_of_tested (client : RawClient (channel S W m) q D)
    (d : Nat) (logs : Tested (q := q) d (Varying.positive q) S
      (fun _ ↦ Data.unchanged) (fun _ j z _ ↦ rawPlayer q D j z)) :
    RawSecure hh S D q :=
  security_original b hk se out ph room small
    (.mirror d logs (client.simulate_mirror b d false))

include b hk se ph room small in
theorem FlexClient.secure_of_tested (client : FlexClient (channel S W m) W T)
    (d : Nat) (logs : Tested (q := q) d (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (fun _ ↦ flexPlayer T)) :
    FlexSecure hh S T :=
  security_tagged b hk se ph room small
    (.mirror d logs (client.simulate_mirror b d false))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
