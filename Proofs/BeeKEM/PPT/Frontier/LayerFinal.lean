module

public import Proofs.BeeKEM.PPT.Frontier.LayerEither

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

open Layers

include b hk se ph room small

theorem FlexClient.secure_of_either (client : FlexClient (channel S W m) W T)
    (ok : ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)),
      Layers.Either (Varying.positive q z) (S.K z) (S.e z)
        (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T a.val z) i (S.S z)) :
    FlexSecure hh S T := by
  apply client.secure_of_layers b hk se ph room small (pair_printed p)
  intro z k pos le a i
  exact Or.inl ((ok z k pos le a i).covers (Actor.tagged_limit (Phase.Private.fix T a.val) z) (Nat.lt_succ_self _))

include out

theorem RawClient.secure_of_either (client : RawClient (channel S W m) q D)
    (ok : ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)),
      Layers.Either (Varying.positive q z) (S.K z) (S.e z)
        Data.unchanged k (fun _ ↦ rawPlayer q D a.val z) i (S.S z)) :
    RawSecure hh S D q := by
  apply client.secure_of_layers b hk se out ph room small (pair_printed p)
  intro z k pos le a i
  exact Or.inl ((ok z k pos le a i).covers (fun _ ↦ Actor.originals_limit q (Phase.Private.fix D a.val) z) (Nat.lt_succ_self _))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
