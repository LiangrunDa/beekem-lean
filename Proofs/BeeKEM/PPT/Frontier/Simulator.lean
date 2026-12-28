module

public import Proofs.BeeKEM.PPT.Frontier.HostComplete
public import Proofs.BeeKEM.PPT.Frontier.ClientLast
public import Proofs.BeeKEM.PPT.Frontier.Assembly
public import Proofs.BeeKEM.PPT.Frontier.InspectCheckpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Phase.Private Phase.Private.Window

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w : Nat → Nat} {H : Book m q L w}

theorem RawClient.simulate (client : RawClient (channel S W m) q D)
    (b : Boxes p) (rows : Inspect.RowsCode r H) (c : Bool) :
    RawProtocol p H (fun _ ↦ D) c := by
  obtain ⟨u,host⟩ := Host.raw p b
  exact client.protocol channel_standard host (rows.rawAudit p c)

theorem FlexClient.simulate (client : FlexClient (channel S W m) W T)
    (b : Boxes p) (rows : Inspect.RowsCode r H) (c : Bool) :
    FlexProtocol p H (fun _ ↦ T) c := by
  obtain ⟨u,host⟩ := Host.flexible p b
  exact client.protocol channel_standard host (rows.flexAudit p c)

theorem RawClient.simulate_view (client : RawClient (channel S W m) q D)
    (b : Boxes p) (rows : Inspect.RowsCode r H) (c : Bool) :
    RawProtocol p H (rawView S q D) c := by
  obtain ⟨u,host⟩ := Host.raw p b
  exact client.view_protocol host rows c

theorem FlexClient.simulate_view (client : FlexClient (channel S W m) W T)
    (b : Boxes p) (rows : Inspect.RowsCode r H) (c : Bool) :
    FlexProtocol p H (flexView S T) c := by
  obtain ⟨u,host⟩ := Host.flexible p b
  exact client.view_protocol host rows c

theorem RawClient.simulate_last (client : RawClient (channel S W m) q D)
    (b : Boxes p) (rows : Inspect.RowsCode r H) (c : Bool) :
    RawProtocol p H (Last.plainOnly q D) c := by
  obtain ⟨u,host⟩ := Host.raw p b
  exact client.last_protocol host rows c

theorem FlexClient.simulate_last (client : FlexClient (channel S W m) W T)
    (b : Boxes p) (rows : Inspect.RowsCode r H) (c : Bool) :
    FlexProtocol p H (Last.tagOnly T) c := by
  obtain ⟨u,host⟩ := Host.flexible p b
  exact client.last_protocol host rows c

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
