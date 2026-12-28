module

public import Proofs.BeeKEM.PPT.Frontier.LitTrace

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Levels Levels.Family
open Oracle.RandomBits (clipped)
open Phase.Private (Tagged rawPlayer flexPlayer fix_eq)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

open Cslib Turing.MultiTapeTM ComputableInPolyTime

namespace HistoryClient

abbrev Cut (r : Nat → Nat) := ∀ z : Nat, Nat → Fin (Phase.Private.count r z) → Nat

def Uniform (q : Nat → Nat) (u : Cut r) : Prop :=
  ∃ f, Fast f ∧ ∀ z k (t : Fin (Phase.Private.count r z)), f ((z,k),toss t) = u z (clipped q z k) t

def zero (r : Nat → Nat) : Cut r := fun _ _ _ ↦ 0

theorem fast_zero (q r : Nat → Nat) : Uniform q (zero r) :=
  ⟨fun _ ↦ 0, ComputableInPolyTime.const 0,fun _ _ _ ↦ rfl⟩

abbrev State (P : Nat → Suite) (bits m : Nat → Nat) (σ : Nat → Type) :=
  fun z ↦ ClientView.Board (m z) (P z) (bits z) (σ z)

def raw (S : Setup P bits) (q : Nat → Nat) (u : Cut r)
    (D : Phase.Private.Original P bits m σ r) (a : Nat) :
    Phase.Private.Original P bits m (State P bits m σ) r :=
  fun z t ↦ ⟨actor (u z a t) (S.fill z) ((PPT.window q a).win z) (D z t).value,
    (D z t).steps + 3⟩

def flex (S : Setup P bits) (u : Cut r) (T : Tagged P bits m q σ r) (a : Nat) :
    Tagged P bits m q (State P bits m σ) r :=
  fun z t ↦ ⟨fun ids ↦ ⟨actor (u z a t) (S.fill z) ((PPT.window q a).win z) ((T z t).value ids).value,
    ((T z t).value ids).steps + 3⟩,(T z t).steps + 3⟩

theorem raw_play (S : Setup P bits) (q : Nat → Nat) (u : Cut r)
    (D : Phase.Private.Original P bits m σ r) (a z : Nat) (t : Fin (Phase.Private.count r z)) :
    rawPlayer q (raw S q u D a) t.val z = VisibleRoute.Prefix.run (u z a t)
      (Redact.overlay (S.fill z) ((PPT.window q a).win z) (rawPlayer q D t.val z)) := by
  simp only [rawPlayer, Actor.originals, fix_eq, raw, player]

theorem flex_play (S : Setup P bits) (u : Cut r) (T : Tagged P bits m q σ r)
    (a z : Nat) (t : Fin (Phase.Private.count r z)) :
    flexPlayer (flex S u T a) t.val z = fun ids ↦ VisibleRoute.Prefix.run (u z a t)
      (Redact.overlay (S.fill z) ((PPT.window q a).win z) (flexPlayer T t.val z ids)) := by
  funext ids
  simp only [flexPlayer, Actor.tagged, Actor.select, fix_eq, flex, player]

end HistoryClient

variable {S : Setup P bits} {W : Wire P} {u : HistoryClient.Cut r}
    {D : Phase.Private.Original P bits m σ r} {T : Tagged P bits m q σ r}

theorem RawClient.history (client : RawClient (channel S W m) q D) (p : Inputs S W m q r)
    (hf : HistoryClient.Uniform q u) :
    RawControl (channel S W m) q (HistoryClient.raw S q u D) := by
  obtain ⟨f,fast,correct⟩ := hf
  obtain ⟨a,b,time,poly,ok⟩ := client.control
  obtain ⟨room,fit⟩ := ClientView.fit p treeBuilder
  refine ⟨HistoryClient.program S m q f a, TrimClient.space room b,
    HistoryClient.program_time p fast time, TrimClient.space_poly fit.poly poly, ?_⟩
  intro z k t
  obtain ⟨e,acts⟩ := ok z k t
  exact ⟨TrimClient.memory S W m q z k (toss t) e,
    HistoryClient.acts fit (correct z k t) (tags := []) acts⟩

theorem FlexClient.history (client : FlexClient (channel S W m) W T) (p : Inputs S W m q r)
    (hf : HistoryClient.Uniform q u) :
    FlexControl (channel S W m) W (HistoryClient.flex S u T) := by
  obtain ⟨f,fast,correct⟩ := hf
  obtain ⟨a,b,time,poly,ok⟩ := client.control
  obtain ⟨room,fit⟩ := ClientView.fit p treeBuilder
  refine ⟨HistoryClient.program S m q f a, TrimClient.space room b,
    HistoryClient.program_time p fast time, TrimClient.space_poly fit.poly poly, ?_⟩
  intro z k t tags
  obtain ⟨e,acts⟩ := ok z k t tags
  exact ⟨TrimClient.memory S W m q z k (toss t) e,
    HistoryClient.acts fit (correct z k t) (tags := publicCode W z tags) acts⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
