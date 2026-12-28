module

public import Proofs.BeeKEM.PPT.Frontier.NestedFinal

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

open Phase.Private.Window

namespace NestedClient

variable {a : Driver}

theorem view_time (p : Inputs S W m q r) (time : a.Time) :
    (drive (ClientView.drive treeBuilder S m q) a).Time where
  boot := by
    have w := ComputableInPolyTime.id' (encIn := encBits)
    have input := right_time w
    have inner := time.boot.comp (pair_time (left_time w) input)
    exact ClientView.pack_time (ClientView.settings_time p) (.const absent) (.const (pair absent []))
      (Inspect.qSeen_time input) (.const absent) inner
  move := (ClientView.drive_time treeBuilder p time).move
  resume := (ClientView.drive_time treeBuilder p time).resume

variable {τ : Type} {room bound : Nat → Nat} {z : Nat}
    {C : Actor (User (m z)) (Phase.Answer (User (m z)) (P z) (bits z)) τ}
    {e : τ → Word} {tape tags : Word}

theorem view_acts (fit : ClientView.Fit S m q treeBuilder room) (k : Nat)
    (ok : Acts a C requestCode (windowInput k ∘ ClientView.entry (m := m) S W z tape tags)
      (responseCode S W z) e (q z+1) bound) :
    Acts (drive (ClientView.drive treeBuilder S m q) a)
      (ClientView.adapt (S.fill z) (ClientView.effective q z k) C) requestCode
      (windowInput k ∘ ClientView.entry (m := m) S W z tape tags) (responseCode S W z)
      (ClientView.store S W m q z k e) (q z+1) (ClientView.reserve room (budget bound)) := by
  refine nested (ClientView.drive treeBuilder S m q) (fit.acts k (fixed ok)) rfl rfl ?_
  intro n le
  have lim : k ≤ ClientView.allowance room n := le.trans (Nat.le_add_right _ _)
  rw [ClientView.reserve, ClientView.reserve, local_eq bound lim]

end NestedClient

theorem RawControl.view (client : RawControl (channel S W m) q B) (p : Inputs S W m q r) :
    RawControl (channel S W m) q (fun a ↦ rawView S q (B a) a) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,fit⟩ := ClientView.fit p treeBuilder
  refine ⟨NestedClient.drive (ClientView.drive treeBuilder S m q) a,
    ClientView.reserve room (NestedClient.budget b), NestedClient.view_time p time,
    ClientView.reserve_poly fit.poly (NestedClient.budget_poly poly), ?_⟩
  intro z k t
  obtain ⟨e,acts⟩ := ok z k t
  exact ⟨ClientView.store S W m q z k e,
    NestedClient.view_acts fit k (tape := toss t) (tags := []) acts⟩

theorem FlexControl.view (client : FlexControl (channel S W m) W U) (p : Inputs S W m q r) :
    FlexControl (channel S W m) W (fun a ↦ flexView S (U a) a) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,fit⟩ := ClientView.fit p treeBuilder
  refine ⟨NestedClient.drive (ClientView.drive treeBuilder S m q) a,
    ClientView.reserve room (NestedClient.budget b), NestedClient.view_time p time,
    ClientView.reserve_poly fit.poly (NestedClient.budget_poly poly), ?_⟩
  intro z k t tags
  obtain ⟨e,acts⟩ := ok z k t tags
  exact ⟨ClientView.store S W m q z k e,
    NestedClient.view_acts fit k (tape := toss t) (tags := publicCode W z tags) acts⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
