module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceBalance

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

include b hk se room small

theorem FlexClient.influence_iff (client : FlexClient (channel S W m) W T) (d : Nat) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (Influence.discrepancy S T d)) :=
  (client.order_iff b hk se room small d).trans (Influence.iff_small S T d)

theorem FlexClient.secure_of_degree (client : FlexClient (channel S W m) W T)
    (ok : ∀ᶠ z in Filter.atTop, Influence.Check S T d z) : FlexSecure hh S T :=
  (client.order_iff b hk se room small d).mpr (Influence.tiny ok)

theorem FlexClient.secure_of_influence (client : FlexClient (channel S W m) W T)
    (ok : ∀ᶠ z in Filter.atTop, Influence.Few S T d z) : FlexSecure hh S T :=
  client.secure_of_degree b hk se room small (ok.mono fun _ h ↦ h.check)

theorem FlexClient.secure_of_approaches (client : FlexClient (channel S W m) W T)
    (ok : Influence.Approaches S T) : FlexSecure hh S T :=
  (client.orders_iff b hk se room small).mpr (Influence.Approaches.precision
    (bounded p.size.queries) ok)

theorem Machine.influence_iff (a : Machine.Program) (d : Nat) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
      UniformSmall (magnitude (Influence.discrepancy S
        (Machine.tagged a (channel S W m) W q r) d)) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).influence_iff
    b hk se room small d

theorem Machine.secure_of_influence (a : Machine.Program)
    (ok : ∀ᶠ z in Filter.atTop, Influence.Few S
      (Machine.tagged a (channel S W m) W q r) d z) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).secure_of_influence
    b hk se room small ok

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
