module

public import Proofs.BeeKEM.PPT.Frontier.AfterSimple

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

open After (OnAccept Affordable Simple priced missed)
open Records.Digits (full)
open Levels.Online

variable {d : Nat → Nat} {e : Nat}

include b hk se room small

omit b hk se in
private theorem after_transfer (p : Inputs S W m q r) {C : Records.Criteria m q r}
    (near : Residual.Close (totalFlex (Varying.positive q) S T) (missed S T C)) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (missed S T C)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [HeightGuard.iff_ki room small p,
    flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T, Phase.Private.flex_eq]
  exact near.iff_small

theorem FlexClient.after_iff (client : FlexClient (channel S W m) W T)
    (hd : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (missed S T (priced m q r d))) :=
  after_transfer room small p (After.priced_close b hk se client hd time)

theorem FlexClient.secure_of_after (client : FlexClient (channel S W m) W T)
    (hd : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary)
    (ok : OnAccept S T (priced m q r d)) : FlexSecure hh S T :=
  (client.after_iff b hk se room small hd time).mpr (ok.small p hk)

theorem FlexClient.after_full_iff (client : FlexClient (channel S W m) W T)
    (cost : Affordable S T) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (missed S T (full m q r))) :=
  after_transfer room small p (After.full_close b hk se client cost)

theorem FlexClient.after_simple_iff (client : FlexClient (channel S W m) W T)
    (ok : OnAccept S T (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t →
      Simple (Varying.positive q z) k i t z e)) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (missed S T (full m q r))) :=
  client.after_full_iff b hk se room small (After.affordable (bounded p.size.queries) ok)

theorem FlexClient.secure_of_simple (client : FlexClient (channel S W m) W T)
    (ok : OnAccept S T (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t ∧
      Simple (Varying.positive q z) k i t z e)) : FlexSecure hh S T := by
  have fee := ok.mono (D := fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t →
    Simple (Varying.positive q z) k i t z e) fun _ _ _ _ _ _ _ _ _ a _ ↦ a.2
  apply (client.after_simple_iff b hk se room small fee).mpr
  exact After.OnAccept.small p hk (ok.mono fun _ _ _ _ _ _ _ _ _ a ↦ a.1)

theorem Machine.after_iff (a : Machine.Program)
    (hd : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
    UniformSmall (magnitude (missed S (Machine.tagged a (channel S W m) W q r) (priced m q r d))) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).after_iff
    b hk se room small hd time

theorem Machine.secure_of_simple (a : Machine.Program)
    (ok : OnAccept S (Machine.tagged a (channel S W m) W q r)
      (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t ∧
        Simple (Varying.positive q z) k i t z e)) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).secure_of_simple
    b hk se room small ok

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
