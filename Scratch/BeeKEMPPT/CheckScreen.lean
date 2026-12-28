module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformScreen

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
    (box : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError)
include box hk se ph room err

open Levels.Family.Disclosure.Reads
open Oracle.RandomBits (clipped)
open Residual (magnitude)

open ScreenLog (masked)
open Phase.Learning

variable {u : ScreenLog.Plan m r}

private def fewScreens (q : Nat → Nat) (e : Nat) : Levels.Family.PublicEvent m :=
  fun z k t ↦ Common.clear (q z) (Common.all (m z)) k t = true ∧
    (Scan.leaks t.log).toFinset.card ≤ e

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A)
    (fast : ScreenLog.Fast q u) (keep : ScreenLog.RawKeeps S q u A) {e : Nat}
    (ok : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (t : Fin (Phase.Private.count r z)) ω,
      let y := Joint.run k (Phase.Private.protocol S (Varying.positive q) m q z)
        Data.unchanged (fun _ ↦ rawPlayer q A t.val z) ω false
      Game.Accept k true y → fewScreens q e z k (masked (u z k t) y)) :
    RawSecure hh S A q :=
  act.secure_of_few (e := e) box hk se out ph room err fast keep ok

example (act : FlexClient (channel S W m) W T)
    (fast : ScreenLog.Fast q u) (keep : ScreenLog.FlexKeeps S u T) {e : Nat}
    (ok : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (t : Fin (Phase.Private.count r z)) ω,
      let y := Joint.run k (Phase.Private.protocol S (Varying.positive q) m q z)
        (Derived.transform (S.enc z) (S.decode z)) (flexPlayer T t.val z) ω false
      Game.Accept k true y → fewScreens q e z k (masked (u z k t) y)) :
    FlexSecure hh S T :=
  act.secure_of_few (e := e) box hk se ph room err fast keep ok

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A)
    (fast : ScreenLog.Fast q u) (keep : ScreenLog.RawKeeps S q u A) (e j : Nat) :
    RawBound hh S A q (magnitude (ScreenLog.loss e j (q := q) (Varying.positive q) S
      (fun _ ↦ Data.unchanged) u (fun a z _ ↦ rawPlayer q A a z))) :=
  act.screen_bound box hk se out ph room err fast keep e j

example (act : FlexClient (channel S W m) W T)
    (fast : ScreenLog.Fast q u) (keep : ScreenLog.FlexKeeps S u T) (e j : Nat) :
    FlexBound hh S T (magnitude (ScreenLog.loss e j (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) u (flexPlayer T))) :=
  act.screen_bound box hk se ph room err fast keep e j

end BeeKEMUniformScreen
