module

public import Proofs.BeeKEM.PPT.Frontier.ClientLastTrace

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q r L w : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {H : Book m q L w} {p : Inputs S W m q r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r} {c : Bool}

variable {A : Phase.Private.Original P bits m σ r} {T : Phase.Private.Tagged P bits m q σ r}
    {server : Server}

theorem RawClient.last (client : RawClient (channel S W m) q A) (p : Inputs S W m q r) :
    RawControl (channel S W m) q (Last.plainOnly q A) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,enough⟩ := ClientView.fit p treeBuilder
  refine ⟨ClientLast.drive treeBuilder m q a, ClientLast.space room b,
    ClientLast.drive_time treeBuilder p time, ClientLast.space_poly enough.poly poly, ?_⟩
  intro z k t
  obtain ⟨e,acts⟩ := ok z t
  exact ⟨ClientLast.store m q z k e,
    ClientLast.acts treeBuilder enough k (tape := toss t) (tags := []) acts⟩

theorem FlexClient.last (client : FlexClient (channel S W m) W T) (p : Inputs S W m q r) :
    FlexControl (channel S W m) W (Last.tagOnly T) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,enough⟩ := ClientView.fit p treeBuilder
  refine ⟨ClientLast.drive treeBuilder m q a, ClientLast.space room b,
    ClientLast.drive_time treeBuilder p time, ClientLast.space_poly enough.poly poly, ?_⟩
  intro z k t tags
  obtain ⟨e,acts⟩ := ok z t tags
  exact ⟨ClientLast.store m q z k e,
    ClientLast.acts treeBuilder enough k (tape := toss t) (tags := publicCode W z tags) acts⟩

theorem RawClient.last_protocol (client : RawClient (channel S W m) q A)
    (host : RawServer p (channel S W m) (historyHost W m q) server)
    (rows : Inspect.RowsCode r H) (c : Bool) : RawProtocol p H (Last.plainOnly q A) c :=
  (client.last p).protocol (fun _ ↦ rfl) host (rows.rawAudit p c)

theorem FlexClient.last_protocol (client : FlexClient (channel S W m) W T)
    (host : FlexServer p (channel S W m) (historyHost W m q) server)
    (rows : Inspect.RowsCode r H) (c : Bool) : FlexProtocol p H (Last.tagOnly T) c :=
  (client.last p).protocol (fun _ ↦ rfl) host (rows.flexAudit p c)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
