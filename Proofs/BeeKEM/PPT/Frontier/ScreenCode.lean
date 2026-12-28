module

public import Proofs.BeeKEM.PPT.Frontier.ScreenCodeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Levels Levels.Family
open Oracle.RandomBits (clipped)
open Phase.Private (Tagged rawPlayer flexPlayer fix_eq)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

namespace ScreenLog

theorem raw_play (S : Setup P bits) (q : Nat → Nat) (u : Plan m r)
    (D : Phase.Private.Original P bits m σ r) (a z : Nat) (t : Fin (Phase.Private.count r z)) :
    rawPlayer q (raw S q u D a) t.val z = Veil.guard (u z a t) ((PPT.window q a).win z)
      (Redact.overlay (S.fill z) ((PPT.window q a).win z) (rawPlayer q D t.val z)) := by
  simp only [rawPlayer, Actor.originals, fix_eq, raw, Disclosure.PublicKeys.original,
    Veil.code, Redact.code]

theorem flex_play (S : Setup P bits) (u : Plan m r) (T : Tagged P bits m q σ r)
    (a z : Nat) (t : Fin (Phase.Private.count r z)) :
    flexPlayer (flex S u T a) t.val z = fun ids ↦ Veil.guard (u z a t) ((PPT.window q a).win z)
      (Redact.overlay (S.fill z) ((PPT.window q a).win z) (flexPlayer T t.val z ids)) := by
  funext ids
  simp only [flexPlayer, Actor.tagged, fix_eq, flex, Disclosure.PublicKeys.tagged,
    Veil.select, Redact.select]

end ScreenLog

variable {S : Setup P bits} {W : Wire P} {u : ScreenLog.Plan m r}
    {D : Phase.Private.Original P bits m σ r} {T : Tagged P bits m q σ r}

theorem RawClient.screen (client : RawClient (channel S W m) q D) (p : Inputs S W m q r)
    (hf : ScreenLog.Fast q u) :
    RawControl (channel S W m) q (ScreenLog.raw S q u D) := by
  obtain ⟨f,fast,correct⟩ := hf
  obtain ⟨a,b,time,poly,ok⟩ := client.control
  obtain ⟨room,fit⟩ := ClientView.fit p treeBuilder
  refine ⟨TrimClient.program S m q f a, TrimClient.space room b,
    TrimClient.program_time p fast time, TrimClient.space_poly fit.poly poly, ?_⟩
  intro z k t
  obtain ⟨e,acts⟩ := ok z k t
  exact ⟨TrimClient.memory S W m q z k (toss t) e,
    TrimClient.acts fit (correct z k t) (tags := []) acts⟩

theorem FlexClient.screen (client : FlexClient (channel S W m) W T) (p : Inputs S W m q r)
    (hf : ScreenLog.Fast q u) :
    FlexControl (channel S W m) W (ScreenLog.flex S u T) := by
  obtain ⟨f,fast,correct⟩ := hf
  obtain ⟨a,b,time,poly,ok⟩ := client.control
  obtain ⟨room,fit⟩ := ClientView.fit p treeBuilder
  refine ⟨TrimClient.program S m q f a, TrimClient.space room b,
    TrimClient.program_time p fast time, TrimClient.space_poly fit.poly poly, ?_⟩
  intro z k t tags
  obtain ⟨e,acts⟩ := ok z k t tags
  exact ⟨TrimClient.memory S W m q z k (toss t) e,
    TrimClient.acts fit (correct z k t) (tags := publicCode W z tags) acts⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
