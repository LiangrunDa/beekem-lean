module

public import Proofs.BeeKEM.PPT.Frontier.MovingBalance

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

open Moving (excluded)
variable {G : Moving.Plans m q L r}
variable {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {B : Nat → Phase.Private.Original P bits m σ r}

include b hk se ph room small

theorem FlexClient.moving_iff (client : FlexClient (channel S W m) W T) (u : Moving.Printed G) :
    FlexSecure hh S T ↔
      UniformSmall (magnitude (Family.cut q (Records.loss S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z) (Moving.available G)))) :=
  letI : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  letI : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let hki := flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T
  let value := client.moving_close b hk se u
  Iff.trans (b := UniformSmall (flexKI S (Varying.positive q) T))
    ⟨fun secure ↦ hki ▸ secure.1, flex_of_height hh (Varying.positive q) S room
      (fun _ ↦ Nat.le_succ _) (bounded p.size.members) (bounded p.size.queries) ph small T⟩
    (by rw [Phase.Private.flex_eq]; exact value.iff_small)

theorem FlexClient.secure_of_online (client : FlexClient (channel S W m) W T) (u : Moving.Printed G)
    (cover : Records.Covered S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
      (fun z a ↦ flexPlayer T a.val z) (Moving.available G)) :
    FlexSecure hh S T :=
  (client.moving_iff b hk se ph room small u).mpr (PPT.uniform_of_zero cover.zero)

include out

theorem RawClient.moving_iff (client : RawClient (channel S W m) q D) (u : Moving.Printed G) :
    RawSecure hh S D q ↔
      UniformSmall (magnitude (Family.cut q (Records.loss S (fun _ ↦ Data.unchanged)
        (fun z a _ ↦ rawPlayer q D a.val z) (Moving.available G)))) :=
  letI : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  letI : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let hki := raw_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) D
  let value := client.moving_close b hk se out u
  Iff.trans (b := UniformSmall (rawKI S (Varying.positive q) D q))
    ⟨fun secure ↦ hki ▸ secure.1, raw_of_height hh (Varying.positive q) S room
      (fun _ ↦ Nat.le_succ _) (bounded p.size.members) (bounded p.size.queries) ph small D⟩
    (by rw [Phase.Private.raw_eq]; exact value.iff_small)

theorem RawClient.secure_of_online (client : RawClient (channel S W m) q D) (u : Moving.Printed G)
    (cover : Records.Covered S (fun _ ↦ Data.unchanged)
      (fun z a _ ↦ rawPlayer q D a.val z) (Moving.available G)) :
    RawSecure hh S D q :=
  (client.moving_iff b hk se out ph room small u).mpr (PPT.uniform_of_zero cover.zero)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
