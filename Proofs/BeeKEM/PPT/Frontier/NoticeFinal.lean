module

public import Proofs.BeeKEM.PPT.Frontier.NoticeCovered
public import Proofs.BeeKEM.PPT.Frontier.HeightGuardMain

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

variable {s : Nat → Nat} {Y : Notice.Signal P q r s}
    {G : Moving.Plans m q L (Extra.width r s)}

include b hk se room small

theorem FlexClient.signal_iff (client : FlexClient (channel S W m) W T)
    (u : Notice.Fast W m Y) (v : Moving.Printed G) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (Family.cut q (Notice.missed S Y G (fun _ ↦ T)))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [HeightGuard.iff_ki room small p,
    flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T, Phase.Private.flex_eq]
  exact (Notice.close b hk se client.control u v).iff_small

theorem FlexClient.secure_of_signal (client : FlexClient (channel S W m) W T)
    (u : Notice.Fast W m Y) (v : Moving.Printed G) (ok : Notice.Covered S Y G T) :
    FlexSecure hh S T :=
  (client.signal_iff b hk se room small u v).mpr (PPT.uniform_of_zero ok.zero)

theorem Machine.secure_of_signal (a : Machine.Program)
    (u : Notice.Fast W m Y) (v : Moving.Printed G)
    (ok : Notice.Covered S Y G (Machine.tagged a (channel S W m) W q r)) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).secure_of_signal
    b hk se room small u v ok

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
