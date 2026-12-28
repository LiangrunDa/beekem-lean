module

public import Proofs.BeeKEM.PPT.Frontier.FairIdeal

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

open FairRows
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

include b hk se ph room small

theorem FlexClient.secure_of_ideal_fits (client : FlexClient (channel S W m) W T)
    {d : Nat → Nat} (poly : PolyBound d)
    (ok : IdealFits d (q := q) (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)) : FlexSecure hh S T :=
  (client.outside_iff b hk se ph room small (ok.matching poly)).mpr ok.small

include out

theorem RawClient.secure_of_ideal_fits (client : RawClient (channel S W m) q D)
    {d : Nat → Nat} (poly : PolyBound d)
    (ok : IdealFits d (q := q) (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q D j z)) : RawSecure hh S D q :=
  (client.outside_iff b hk se out ph room small (ok.matching poly)).mpr ok.small

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
