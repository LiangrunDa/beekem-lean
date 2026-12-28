module

public import Proofs.BeeKEM.PPT.Frontier.BeaconClose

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

theorem FlexClient.beacon_iff (client : FlexClient (channel S W m) W T) (d : Nat) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (missed S T (Beacon.cheap m q r d))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [HeightGuard.iff_ki room small p,
    flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T, Phase.Private.flex_eq]
  exact (Beacon.interval d b hk se client).iff_small

theorem FlexClient.late_counters_iff (client : FlexClient (channel S W m) W T)
    (ok : OnAccept S T (Beacon.few m q r d)) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (missed S T (full m q r))) :=
  (client.beacon_iff b hk se room small d).trans (After.replace p hk (Beacon.enough ok)).iff_small

theorem FlexClient.secure_of_late_counters (client : FlexClient (channel S W m) W T)
    (ok : OnAccept S T (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t ∧
      (Beacon.counters t).card ≤ d)) : FlexSecure hh S T := by
  refine (client.late_counters_iff b hk se room small (d := d) ?_).mpr ?_
  · exact ok.mono fun _ _ _ _ _ _ _ _ _ a _ ↦ .inl a.2
  exact After.OnAccept.small p hk (ok.mono fun _ _ _ _ _ _ _ _ _ a ↦ a.1)

theorem FlexClient.secure_of_late_peers (client : FlexClient (channel S W m) W T)
    (ok : OnAccept S T (Beacon.peers m q r d)) : FlexSecure hh S T :=
  (client.beacon_iff b hk se room small d).mpr ((Beacon.local_cover ok).small p hk)

theorem FlexClient.secure_of_late (client : FlexClient (channel S W m) W T)
    (ok : OnAccept S T (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t ∧
      Before.later t ≤ d)) : FlexSecure hh S T :=
  client.secure_of_late_counters b hk se room small (d := d) (ok.mono
    fun _ _ _ _ _ _ t _ _ test ↦ ⟨test.1,(Beacon.counters_later t).trans test.2⟩)

theorem Machine.beacon_iff (a : Machine.Program) (d : Nat) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
    UniformSmall (magnitude (missed S (Machine.tagged a (channel S W m) W q r)
      (Beacon.cheap m q r d))) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).beacon_iff
    b hk se room small d

theorem Machine.secure_of_late_peers (a : Machine.Program)
    (ok : OnAccept S (Machine.tagged a (channel S W m) W q r) (Beacon.peers m q r d)) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).secure_of_late_peers
    b hk se room small ok

theorem Machine.secure_of_late (a : Machine.Program)
    (ok : OnAccept S (Machine.tagged a (channel S W m) W q r)
      (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t ∧ Before.later t ≤ d)) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).secure_of_late
    b hk se room small ok

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
