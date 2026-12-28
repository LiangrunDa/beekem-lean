module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformPilot

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Proofs.BeeKEM.Security.PPT
open Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.PPT.Frontier.Fields
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Phase.Private.Original P bits m σ r} {T : Tagged P bits m q σ r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z}
    (box : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError)
include box hk se room err

open Levels.Online

example (client : FlexClient (channel S W m) W T) (ok : Pilot.Packed S T) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (Levels.Family.cut q
      (Records.loss (r := r) S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z) (fun z k _ i t ↦
          (Levels.Evidence.byLog (q z) (Varying.height q z) k t).optimal.keep i =
            Varying.height q z)))) :=
  client.pilot_iff box hk se room err ok

example (client : FlexClient (channel S W m) W T) {l : Nat → Nat} (pl : PolyBound l)
    (bound : ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z + 2 → ∀ a i bit c,
      (Pilot.support S T z k a i bit c).card ≤ l z) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (After.missed S T
      (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t))) :=
  client.pilot_support_iff box hk se room err pl bound

example (a : Machine.Program)
    (ok : Pilot.Packed S (Machine.tagged a (channel S W m) W q r))
    (good : After.OnAccept S (Machine.tagged a (channel S W m) W q r)
      (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t)) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  Machine.secure_of_pilot box hk se room err a ok good

end BeeKEMUniformPilot
