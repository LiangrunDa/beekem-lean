module

public import Proofs.BeeKEM.PPT.Frontier.FocusClientTrace

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {D : Phase.Private.Original P bits m σ r} {T : Phase.Private.Tagged P bits m q σ r}

theorem RawClient.single (client : RawClient (channel S W m) q D) (p : Inputs S W m q r) :
    RawControl (channel S W m) q (Phase.Private.Single.raw q D) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,fit⟩ := FocusClient.room_exists p.size
  refine ⟨FocusClient.drive bits m q r a, FocusClient.space room b,
    FocusClient.drive_time p.size time, FocusClient.space_poly fit.poly poly, ?_⟩
  intro z k t
  obtain ⟨e,acts⟩ := ok z (FocusClient.first t)
  exact ⟨FocusClient.store (P := P) m k t e, fit.acts k (t := t) (tags := []) acts⟩

theorem FlexClient.single (client : FlexClient (channel S W m) W T) (p : Inputs S W m q r) :
    FlexControl (channel S W m) W (Phase.Private.Single.flex T) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,fit⟩ := FocusClient.room_exists p.size
  refine ⟨FocusClient.drive bits m q r a, FocusClient.space room b,
    FocusClient.drive_time p.size time, FocusClient.space_poly fit.poly poly, ?_⟩
  intro z k t tags
  obtain ⟨e,acts⟩ := ok z (FocusClient.first t) tags
  exact ⟨FocusClient.store (P := P) m k t e,
    fit.acts k (t := t) (tags := publicCode W z tags) acts⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
