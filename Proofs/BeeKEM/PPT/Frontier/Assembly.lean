module

public import Proofs.BeeKEM.PPT.Frontier.ClientGame
public import Proofs.BeeKEM.PPT.Frontier.Security
public import Proofs.BeeKEM.PPT.Frontier.LedgerSize

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

theorem channel_standard : (channel S W m).Standard := fun _ ↦ rfl

variable {p : Inputs S W m q r} {σ : Nat → Type} {T : Tagged P bits m q σ r}
    {D : Phase.Private.Original P bits m σ r} {server : Server} {audit : Inspector}
    {L w : Nat → Nat} {H : Book m q L w}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem RawClient.route (actor : RawClient (channel S W m) q D)
    (host : RawServer p (channel S W m) (historyHost W m q) server)
    (check : RawAudit p (channel S W m) (historyHost W m q) audit H false)
    (rows : ComputableInPolyTime L encUnary encUnary)
    (small : UniformSmall (magnitude (H.residual (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun _ j z _ ↦ rawPlayer q D j z)))) :
    RawRoute p D :=
  .direct H rows (actor.protocol channel_standard host check) small

theorem FlexClient.route (actor : FlexClient (channel S W m) W T)
    (host : FlexServer p (channel S W m) (historyHost W m q) server)
    (check : FlexAudit p (channel S W m) (historyHost W m q) audit H false)
    (rows : ComputableInPolyTime L encUnary encUnary)
    (small : UniformSmall (magnitude (H.residual (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun _ ↦ flexPlayer T)))) :
    FlexRoute p T :=
  .direct H rows (actor.protocol channel_standard host check) small

theorem raw_public_bridge (actor : RawClient (channel S W m) q D)
    (wrap : RawClient (channel S W m) q D → RawControl (channel S W m) q (rawView S q D))
    (host : RawServer p (channel S W m) (historyHost W m q) server)
    (check : RawAudit p (channel S W m) (historyHost W m q) audit (singleRow m q) false)
    (only : ∀ z i, Redact.PublicOnly (fix D i z) (q z+1)) :
    RawRoute p D :=
  .publicOnly only ((wrap actor).protocol channel_standard host check)

theorem flex_public_bridge (actor : FlexClient (channel S W m) W T)
    (wrap : FlexClient (channel S W m) W T → FlexControl (channel S W m) W (flexView S T))
    (host : FlexServer p (channel S W m) (historyHost W m q) server)
    (check : FlexAudit p (channel S W m) (historyHost W m q) audit (singleRow m q) false)
    (only : ∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1)) :
    FlexRoute p T :=
  .publicOnly only ((wrap actor).protocol channel_standard host check)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
