module

public import Proofs.BeeKEM.PPT.Frontier.EndClientTrace

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {A : Phase.Private.Original P bits m σ r} {T : Phase.Private.Tagged P bits m q σ r}

theorem EndClient.clip_twice (q : Nat → Nat) (z k : Nat) :
    clipped q z (clipped q z k) = clipped q z k :=
  min_eq_left (Oracle.RandomBits.clipped_le q z k)

theorem RawClient.filtered (client : RawClient (channel S W m) q A) (p : Inputs S W m q r)
    {F : EndClient.Code} (fast : EndClient.Fast F) :
    RawControl (channel S W m) q (EndClient.raw q F A) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,enough⟩ := ClientView.fit p treeBuilder
  refine ⟨EndClient.drive m q F a, ClientLast.space room b, EndClient.drive_time p fast time,
    ClientLast.space_poly enough.poly poly, ?_⟩
  intro z k t
  obtain ⟨e,acts⟩ := ok z t
  refine ⟨EndClient.store m q z k e, ?_⟩
  simp only [EndClient.raw, EndClient.clip_twice]
  exact EndClient.acts enough F k (tape := toss t) (tags := []) acts

theorem FlexClient.filtered (client : FlexClient (channel S W m) W T) (p : Inputs S W m q r)
    {F : EndClient.Code} (fast : EndClient.Fast F) :
    FlexControl (channel S W m) W (EndClient.flex F T) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,enough⟩ := ClientView.fit p treeBuilder
  refine ⟨EndClient.drive m q F a, ClientLast.space room b, EndClient.drive_time p fast time,
    ClientLast.space_poly enough.poly poly, ?_⟩
  intro z k t tags
  obtain ⟨e,acts⟩ := ok z t tags
  refine ⟨EndClient.store m q z k e, ?_⟩
  simp only [EndClient.flex, EndClient.clip_twice]
  exact EndClient.acts enough F k (tape := toss t) (tags := publicCode W z tags) acts

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
