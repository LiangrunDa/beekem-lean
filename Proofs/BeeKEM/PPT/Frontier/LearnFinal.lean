module

public import Proofs.BeeKEM.PPT.Frontier.LearnExact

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

open Training
open Levels.Family.Disclosure.Reads

variable {U : Nat → Tagged P bits m q σ r} {B : Nat → Phase.Private.Original P bits m σ r}
    {N : Nat → Nat}

include b hk se ph room small

theorem FlexClient.sample_iff (client : FlexClient (channel S W m) W T)
    (time : ComputableInPolyTime N encUnary encUnary) :
    FlexSecure hh S T ↔ UniformSmall (magnitude
      (residual S true (flexActors (fun _ ↦ T)) N)) :=
  Ranking.flex_at_iff ph room small p (client.control.sample_close b hk se time)

theorem FlexClient.invalid_iff (client : FlexClient (channel S W m) W T)
    (pack : Packed S true (flexActors (fun _ ↦ T))) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (Family.cut q
      (Many.flexGap (Varying.positive q) S T (invalid m q)))) :=
  Ranking.flex_at_iff ph room small p (client.control.invalid_close b hk se pack)

theorem FlexClient.secure_of_packed (client : FlexClient (channel S W m) W T)
    (pack : Packed S true (flexActors (fun _ ↦ T)))
    (ready : Filled S true (flexActors (fun _ ↦ T))) :
    FlexSecure hh S T := by
  have lim : Training.Bounded (flexActors (fun _ ↦ T)) :=
    fun z _ a ↦ Actor.tagged_limit (Phase.Private.fix T a.val) z
  have zero := unfilled_zero lim ready
  apply (client.invalid_iff b hk se ph room small pack).mpr
  exact zero

include out

theorem RawClient.sample_iff (client : RawClient (channel S W m) q D)
    (time : ComputableInPolyTime N encUnary encUnary) :
    RawSecure hh S D q ↔ UniformSmall (magnitude
      (residual S false (rawActors q (fun _ ↦ D)) N)) :=
  Ranking.raw_at_iff ph room small p (client.control.sample_close b hk se out time)

theorem RawClient.invalid_iff (client : RawClient (channel S W m) q D)
    (pack : Packed S false (rawActors q (fun _ ↦ D))) :
    RawSecure hh S D q ↔ UniformSmall (magnitude (Family.cut q
      (Many.rawGap (Varying.positive q) S D q (invalid m q)))) :=
  Ranking.raw_at_iff ph room small p (client.control.invalid_close b hk se out pack)

theorem RawClient.secure_of_packed (client : RawClient (channel S W m) q D)
    (pack : Packed S false (rawActors q (fun _ ↦ D)))
    (ready : Filled S false (rawActors q (fun _ ↦ D))) :
    RawSecure hh S D q := by
  have lim : Training.Bounded (rawActors q (fun _ ↦ D)) :=
    fun z _ a _ ↦ Actor.originals_limit q (Phase.Private.fix D a.val) z
  have zero := unfilled_zero lim ready
  apply (client.invalid_iff b hk se out ph room small pack).mpr
  exact zero

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
