module

public import Proofs.BeeKEM.PPT.Frontier.ClientTrace
public import Proofs.BeeKEM.PPT.Frontier.TreeBuilder
public import Proofs.BeeKEM.PPT.Frontier.InspectSingle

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

open ClientView (fit drive drive_time reserve_poly)

variable {A : Phase.Private.Original P bits m σ r} {T : Phase.Private.Tagged P bits m q σ r}
    {server : Server}

theorem RawClient.view (client : RawClient (channel S W m) q A) (p : Inputs S W m q r) :
    RawControl (channel S W m) q (rawView S q A) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,enough⟩ := fit p treeBuilder
  refine ⟨drive treeBuilder S m q a, ClientView.reserve room b,
    drive_time treeBuilder p time, reserve_poly enough.poly poly, ?_⟩
  intro z k t
  obtain ⟨e,acts⟩ := ok z t
  exact ⟨ClientView.store S W m q z k e, enough.acts k (tape := toss t) (tags := []) acts⟩

theorem FlexClient.view (client : FlexClient (channel S W m) W T) (p : Inputs S W m q r) :
    FlexControl (channel S W m) W (flexView S T) := by
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,enough⟩ := fit p treeBuilder
  refine ⟨drive treeBuilder S m q a, ClientView.reserve room b,
    drive_time treeBuilder p time, reserve_poly enough.poly poly, ?_⟩
  intro z k t tags
  obtain ⟨e,acts⟩ := ok z t tags
  exact ⟨ClientView.store S W m q z k e,
    enough.acts k (tape := toss t) (tags := publicCode W z tags) acts⟩

theorem RawClient.view_protocol (client : RawClient (channel S W m) q A)
    (host : RawServer p (channel S W m) (historyHost W m q) server)
    (rows : Inspect.RowsCode r H) (c : Bool) : RawProtocol p H (rawView S q A) c :=
  (client.view p).protocol (fun _ ↦ rfl) host (rows.rawAudit p c)

theorem FlexClient.view_protocol (client : FlexClient (channel S W m) W T)
    (host : FlexServer p (channel S W m) (historyHost W m q) server)
    (rows : Inspect.RowsCode r H) (c : Bool) : FlexProtocol p H (flexView S T) c :=
  (client.view p).protocol (fun _ ↦ rfl) host (rows.flexAudit p c)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
