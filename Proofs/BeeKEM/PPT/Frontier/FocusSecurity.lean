module

public import Proofs.BeeKEM.PPT.Frontier.FocusClient
public import Proofs.BeeKEM.PPT.Frontier.FocusBound
public import Proofs.BeeKEM.PPT.Frontier.FocusIdeal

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

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

include b hk se ph room small

theorem FlexClient.bounds (client : FlexClient (channel S W m) W T) :
    FlexBound hh S T (amplify q (flexRisk S T)) :=
  (client.single p).focus_bound b hk se ph room small

theorem FlexClient.secure_of_risk (client : FlexClient (channel S W m) W T)
    (rare : UniformSmall (magnitude (flexRisk S T))) :
    FlexSecure hh S T :=
  (client.bounds b hk se ph room small).secure (rare.mul_poly (half_poly (bounded p.size.queries)))

theorem FlexClient.secure_of_ideal (client : FlexClient (channel S W m) W T)
    (ideal : Focus.Ideal (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)) :
    FlexSecure hh S T :=
  client.secure_of_risk b hk se ph room small ideal.small

theorem FlexClient.secure_of_size (client : FlexClient (channel S W m) W T)
    (size : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 3) :
    FlexSecure hh S T :=
  (client.single p).focus_absent b hk se ph room small
    (Focus.absent_of_size (fun a j ↦ Actor.tagged_limit (fix (Single.flex T a) j)) size)

include out

theorem RawClient.bounds (client : RawClient (channel S W m) q D) :
    RawBound hh S D q (amplify q (rawRisk S D q)) :=
  (client.single p).focus_bound b hk se out ph room small

theorem RawClient.secure_of_risk (client : RawClient (channel S W m) q D)
    (rare : UniformSmall (magnitude (rawRisk S D q))) :
    RawSecure hh S D q :=
  (client.bounds b hk se out ph room small).secure
    (rare.mul_poly (half_poly (bounded p.size.queries)))

theorem RawClient.secure_of_ideal (client : RawClient (channel S W m) q D)
    (ideal : Focus.Ideal (q := q) (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q D j z)) :
    RawSecure hh S D q :=
  client.secure_of_risk b hk se out ph room small ideal.small

theorem RawClient.secure_of_size (client : RawClient (channel S W m) q D)
    (size : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 3) :
    RawSecure hh S D q :=
  (client.single p).focus_absent b hk se out ph room small
    (Focus.absent_of_size (fun a j z _ ↦ Actor.originals_limit q (fix (Single.raw q D a) j) z) size)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
