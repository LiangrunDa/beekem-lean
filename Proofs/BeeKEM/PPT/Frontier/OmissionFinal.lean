module

public import Proofs.BeeKEM.PPT.Frontier.OmissionStable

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

open Records.Digits (full)
open After (OnAccept missed)

open Levels.Online

variable {d : Nat}

variable {e d : Nat}

include b hk se room small

theorem FlexClient.omission_iff (client : FlexClient (channel S W m) W T) (e d : Nat) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (Omission.residual S T e d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [HeightGuard.iff_ki room small p,
    flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T, Phase.Private.flex_eq]
  exact (Omission.close b hk se client e d).iff_small

theorem FlexClient.trimmed_iff (client : FlexClient (channel S W m) W T)
    (afford : ∀ᶠ z in Filter.atTop, Omission.Affordable S T e d z) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (Omission.loss S T d)) :=
  (client.omission_iff b hk se room small e d).trans (Omission.iff_small afford)

theorem FlexClient.secure_of_omissions (client : FlexClient (channel S W m) W T)
    (afford : ∀ᶠ z in Filter.atTop, Omission.Affordable S T e d z)
    (ok : ∀ᶠ z in Filter.atTop, Omission.Stable S T d z) : FlexSecure hh S T :=
  (client.trimmed_iff b hk se room small afford).mpr (Omission.tiny ok)

theorem Machine.omission_iff (a : Machine.Program) (e d : Nat) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
      UniformSmall (magnitude
        (Omission.residual S (Machine.tagged a (channel S W m) W q r) e d)) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).omission_iff
    b hk se room small e d

theorem Machine.secure_of_omissions (a : Machine.Program)
    (afford : ∀ᶠ z in Filter.atTop, Omission.Affordable S
      (Machine.tagged a (channel S W m) W q r) e d z)
    (ok : ∀ᶠ z in Filter.atTop, Omission.Stable S
      (Machine.tagged a (channel S W m) W q r) d z) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).secure_of_omissions
    b hk se room small afford ok

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
