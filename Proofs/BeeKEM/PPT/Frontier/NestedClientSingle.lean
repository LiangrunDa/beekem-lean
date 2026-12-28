module

public import Proofs.BeeKEM.PPT.Frontier.NestedClientBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open TreeStack (size_pair size_unary)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

namespace NestedClient

variable {a : Driver}

theorem single_time (sz : Sizes S m q r) (time : a.Time) :
    (drive (FocusClient.drive bits m q r) a).Time where
  boot := by
    have w := ComputableInPolyTime.id' (encIn := encBits)
    have d := FocusClient.setup_time sz
    have input := pair_time (left_time (right_time w))
      (pair_time (left_time d) (Inspect.qSeen_time w))
    have inner := time.boot.comp (pair_time (left_time w) input)
    exact FocusClient.pack_time (right_time d) (.const 0) (.const absent) (.const []) inner
  move := (FocusClient.drive_time sz time).move
  resume := (FocusClient.drive_time sz time).resume

variable {τ : Type} {room bound : Nat → Nat} {z : Nat}
    {C : Actor (User (m z)) (Phase.Answer (User (m z)) (P z) (bits z)) τ}
    {e : τ → Word} {t : FocusClient.Tape bits q r z} {tags : Word}

theorem single_acts (fit : FocusClient.Room bits m q r room) (k : Nat)
    (ok : Acts a C requestCode
      (windowInput k ∘ ClientView.entry (m := m) S W z (toss (FocusClient.first t)) tags)
      (responseCode S W z) e (q z+1) bound) :
    Acts (drive (FocusClient.drive bits m q r) a) (FocusClient.actor (P := P) k t C) requestCode
      (windowInput k ∘ ClientView.entry (m := m) S W z (toss t) tags) (responseCode S W z)
      (FocusClient.store (P := P) m k t e) (q z+1) (FocusClient.space room (budget bound)) := by
  refine nested (FocusClient.drive bits m q r) (fit.acts k (t := t) (fixed ok)) rfl rfl ?_
  intro n le
  rw [FocusClient.space, FocusClient.space, local_eq bound le]

end NestedClient

theorem RawControl.single (client : RawControl (channel S W m) q B) (p : Inputs S W m q r) :
    RawControl (channel S W m) q (fun a ↦ Phase.Private.Single.raw q (B a) a) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,fit⟩ := FocusClient.room_exists p.size
  refine ⟨NestedClient.drive (FocusClient.drive bits m q r) a, FocusClient.space room
    (NestedClient.budget b), NestedClient.single_time p.size time,
    FocusClient.space_poly fit.poly (NestedClient.budget_poly poly), ?_⟩
  intro z k t
  obtain ⟨e,acts⟩ := ok z k (FocusClient.first t)
  exact ⟨FocusClient.store (P := P) m k t e, NestedClient.single_acts fit k (t := t)
    (tags := []) acts⟩

theorem FlexControl.single (client : FlexControl (channel S W m) W U) (p : Inputs S W m q r) :
    FlexControl (channel S W m) W (fun a ↦ Phase.Private.Single.flex (U a) a) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,fit⟩ := FocusClient.room_exists p.size
  refine ⟨NestedClient.drive (FocusClient.drive bits m q r) a, FocusClient.space room
    (NestedClient.budget b), NestedClient.single_time p.size time,
    FocusClient.space_poly fit.poly (NestedClient.budget_poly poly), ?_⟩
  intro z k t tags
  obtain ⟨e,acts⟩ := ok z k (FocusClient.first t) tags
  exact ⟨FocusClient.store (P := P) m k t e, NestedClient.single_acts fit k (t := t)
    (tags := publicCode W z tags) acts⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
