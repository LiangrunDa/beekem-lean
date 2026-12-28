module

public import Proofs.BeeKEM.PPT.Frontier.BeforeSupport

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

variable {e : Nat}

include b hk se room small

theorem FlexClient.before_iff (client : FlexClient (channel S W m) W T)
    (ok : OnAccept S T (Before.limited m q r e)) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (missed S T (full m q r))) :=
  client.pilot_iff b hk se room small
    (Before.packed (bounded p.size.members) (bounded p.size.queries) ok)

theorem FlexClient.secure_of_before (client : FlexClient (channel S W m) W T)
    (ok : OnAccept S T (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t ∧
      (Before.extra (q z) k t).card ≤ e)) : FlexSecure hh S T := by
  refine (client.before_iff b hk se room small (e := e) ?_).mpr ?_
  · exact ok.mono fun _ _ _ _ _ _ _ _ _ a _ ↦ a.2
  exact After.OnAccept.small p hk (ok.mono fun _ _ _ _ _ _ _ _ _ a ↦ a.1)

theorem FlexClient.secure_of_later (client : FlexClient (channel S W m) W T)
    (ok : OnAccept S T (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t ∧
      k * Before.later t ≤ e)) : FlexSecure hh S T :=
  client.secure_of_before b hk se room small (e := e) (ok.mono fun _ _ lo _ _ _ _ run _ a ↦
    ⟨a.1,(Before.decompose run lo).2.trans a.2⟩)

theorem Machine.before_iff (a : Machine.Program)
    (ok : OnAccept S (Machine.tagged a (channel S W m) W q r) (Before.limited m q r e)) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
      UniformSmall (magnitude (missed S (Machine.tagged a (channel S W m) W q r) (full m q r))) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).before_iff
    b hk se room small ok

theorem Machine.secure_of_later (a : Machine.Program)
    (ok : OnAccept S (Machine.tagged a (channel S W m) W q r)
      (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t ∧ k * Before.later t ≤ e)) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).secure_of_later
    b hk se room small ok

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
