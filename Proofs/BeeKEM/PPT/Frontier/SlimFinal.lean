module

public import Proofs.BeeKEM.PPT.Frontier.RangesFinal
public import Proofs.BeeKEM.PPT.Frontier.Solo
public import Proofs.BeeKEM.PPT.Frontier.Slim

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

theorem Slim.solo {M Q h k : Nat} {hh : 0 < h} {i : Wide.Slot Q}
    {t : Transcript (User M)} (lo : 1 ≤ k) (single : M = 0)
    (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t) :
    Cuts.Full hh k i t ∧ RunBook.price hh k i t ≤ 7 := by
  obtain ⟨localPeers,clear,low⟩ := Solo.peers single run hit
  exact ⟨(run.local_full hit localPeers).mpr clear,
    (RunBook.price_exposed run hit lo localPeers).le.trans (low.trans (by decide))⟩

def Slim.clear (m q r : Nat → Nat) : Records.Criteria m q r :=
  fun z _ _ i t ↦ ¬ (1 ≤ m z ∧ 4 ≤ q z ∧ ∃ x, Accounting.blind x i t)

include b hk se room small

theorem FlexClient.seven_iff (client : FlexClient (channel S W m) W T)
    (few : ∀ᶠ z in Filter.atTop, m z = 0 ∨ q z ≤ 6) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (missed S T (Slim.clear m q r))) := by
  refine (client.interval_iff b hk se room small 7).trans (After.replace p hk ?_).iff_small
  filter_upwards [few] with z narrow
  intro k lo _ _ i x y t run hit
  rcases narrow with single | low
  · exact iff_of_true (Slim.solo lo single run hit) (fun bad ↦ (by omega : ¬ 1 ≤ m z) bad.1)
  rw [Ranges.cheap,Slim.short lo low run hit,Slim.clear]
  refine ⟨fun no bad ↦ no bad.2.2, ?_⟩
  rintro none ⟨u,bad⟩
  have need := (Accounting.blind_size run hit bad).2
  exact none ⟨need.1,need.2.2,u,bad⟩

theorem FlexClient.secure_of_four (client : FlexClient (channel S W m) W T)
    (few : ∀ᶠ z in Filter.atTop, m z = 0 ∨ q z ≤ 3) : FlexSecure hh S T := by
  refine (client.interval_iff b hk se room small 7).mpr (After.OnAccept.small p hk ?_)
  filter_upwards [few] with z narrow
  intro k lo _ _ i x y t run hit
  exact narrow.elim (fun single ↦ Slim.solo lo single run hit) (fun low ↦ Slim.four lo low run hit)

theorem Machine.secure_of_four
    (few : ∀ᶠ z in Filter.atTop, m z = 0 ∨ q z ≤ 3) (a : Machine.Program) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).secure_of_four
    b hk se room small few

theorem Machine.solo (single : ∀ᶠ z in Filter.atTop, m z = 0) (a : Machine.Program) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  Machine.secure_of_four b hk se room small (single.mono fun _ h ↦ .inl h) a

omit small in
theorem Machine.checked_four
    (few : ∀ᶠ z in Filter.atTop, m z = 0 ∨ q z ≤ 3)
    (correct : Negligible S.error)
    {check : RoundCheck} (time : RoundCheckTime check) (ok : RoundCheckCorrect S W check)
    (a : Machine.Program) : FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  Machine.secure_of_four b hk se room (honest p hk correct time ok) few a

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
