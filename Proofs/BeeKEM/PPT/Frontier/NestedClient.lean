module

public import Proofs.BeeKEM.PPT.Frontier.NestedClientSingle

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

open Levels
open Oracle.RandomBits (clipped)

variable {a : Driver} {F : EndClient.Code}

theorem filtered_time (p : Inputs S W m q r) (fast : EndClient.Fast F) (time : a.Time) :
    (drive (EndClient.drive m q F) a).Time where
  boot := by
    have w := ComputableInPolyTime.id' (encIn := encBits)
    have inner := time.boot.comp (pair_time (left_time w) (right_time w))
    exact ClientLast.pack_time (ClientLast.setup_time p) (Inspect.qWho_time w)
      (.const (pair absent [])) inner
  move := (EndClient.drive_time p fast time).move
  resume := (EndClient.drive_time p fast time).resume

variable {τ : Type} {room bound : Nat → Nat} {z : Nat}
    {C : Actor (User (m z)) (Phase.Answer (User (m z)) (P z) (bits z)) τ}
    {e : τ → Word} {tape tags : Word}

theorem filtered_acts (fit : ClientView.Fit S m q treeBuilder room) (F : EndClient.Code) (k : Nat)
    (ok : Acts a C requestCode
      (windowInput k ∘ ClientView.entry (m := m) S W z tape tags)
      (responseCode S W z) e (q z+1) bound) :
    Acts (drive (EndClient.drive m q F) a)
      (EndFilter.machine (EndClient.test m q F z (clipped q z k)) C) requestCode
      (windowInput k ∘ ClientView.entry (m := m) S W z tape tags) (responseCode S W z)
      (EndClient.store m q z k e) (q z+1) (ClientLast.space room (budget bound)) := by
  refine nested (EndClient.drive m q F) (EndClient.acts fit F k (fixed ok)) rfl rfl ?_
  intro n le
  rw [ClientLast.space, ClientLast.space, local_eq bound le]

end NestedClient

theorem RawControl.filtered (client : RawControl (channel S W m) q B) (p : Inputs S W m q r)
    {F : EndClient.Code} (fast : EndClient.Fast F) :
    RawControl (channel S W m) q (fun a ↦ EndClient.raw q F (B a) a) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,fit⟩ := ClientView.fit p treeBuilder
  refine ⟨NestedClient.drive (EndClient.drive m q F) a, ClientLast.space room
    (NestedClient.budget b), NestedClient.filtered_time p fast time,
    ClientLast.space_poly fit.poly (NestedClient.budget_poly poly), ?_⟩
  intro z k t
  obtain ⟨e,acts⟩ := ok z k t
  refine ⟨EndClient.store m q z k e, ?_⟩
  simp only [EndClient.raw, EndClient.clip_twice]
  exact NestedClient.filtered_acts fit F k (tape := toss t) (tags := []) acts

theorem FlexControl.filtered (client : FlexControl (channel S W m) W U) (p : Inputs S W m q r)
    {F : EndClient.Code} (fast : EndClient.Fast F) :
    FlexControl (channel S W m) W (fun a ↦ EndClient.flex F (U a) a) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,fit⟩ := ClientView.fit p treeBuilder
  refine ⟨NestedClient.drive (EndClient.drive m q F) a, ClientLast.space room
    (NestedClient.budget b), NestedClient.filtered_time p fast time,
    ClientLast.space_poly fit.poly (NestedClient.budget_poly poly), ?_⟩
  intro z k t tags
  obtain ⟨e,acts⟩ := ok z k t tags
  refine ⟨EndClient.store m q z k e, ?_⟩
  simp only [EndClient.flex, EndClient.clip_twice]
  exact NestedClient.filtered_acts fit F k (tape := toss t) (tags := publicCode W z tags) acts

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
