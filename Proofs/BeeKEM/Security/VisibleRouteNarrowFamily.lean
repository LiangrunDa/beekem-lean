module

public import Proofs.BeeKEM.Security.VisibleRouteNarrowRate
public import Proofs.BeeKEM.Security.VisibleRouteNarrowPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Oracle
open Oracle.RandomBits (clipped)
open Phase.Private.Window
open Levels.Online
open Agreement
open Residual (magnitude)
open Transfer.Supported.UniformTests.Certificates.Local

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k d : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}

open Pinned (Schedule)

variable (w v : Schedule q) (u : Policy m)

theorem flex_narrow_value (T : Tagged P bits m q σ r)
    (fits : VisibleRoute.Narrow.Fits (v.win z) (w.win z) d (u.plan z)) :
    totalFlex hh S (Disclosure.tagged u w.win (PublicKeys.tagged S.fill w T)) z (v.win z) =
      PublicKeys.flexValue hh S T z (w.win z) (u.plan z) := by
  unfold totalFlex Phase.Randomize.avg PublicKeys.flexValue
  apply congrArg Lottery.Retry.mean
  funext j
  dsimp only
  rw [Residual.flexTotal,Disclosure.flex_player,PublicKeys.flex_player,
    VisibleRoute.Narrow.flex_rate _ _ fits.pos fits.le fits.cap]

theorem raw_narrow_value (A : Phase.Private.Original P bits m σ r)
    (fits : VisibleRoute.Narrow.Fits (v.win z) (w.win z) d (u.plan z)) :
    totalRaw m q h hh S (Disclosure.original u w.win (PublicKeys.original S.fill w A)) z (v.win z) =
      PublicKeys.rawValue hh S q A z (w.win z) (u.plan z) := by
  unfold totalRaw Phase.Randomize.avg PublicKeys.rawValue
  apply congrArg Lottery.Retry.mean
  funext j
  dsimp only
  rw [Residual.rawTotal,Disclosure.raw_player,PublicKeys.raw_player,
    VisibleRoute.Narrow.raw_rate _ _ fits.pos fits.le fits.cap]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (pr : PolyBound r)
include pm pq room ok pr
open scoped ENNReal

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_narrow (ready : FlexFast T)
    (fits : ∀ z, VisibleRoute.Narrow.Fits (v.win z) (w.win z) d (u.plan z))
    (all : ∀ z (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        (Derived.transform (S.enc z) (S.decode z))
        (fun x ↦ Redact.player (S.fill z) (u.plan z) (flexPlayer T j.val z (Derived.tags x))) (w.win z) bit ω
      ∀ i : Slot (q z), Screen.Accept (w.win z) i.val t →
        Cuts.Full (Varying.positive q z) (w.win z) i t) :
    Negligible fun z ↦ ENNReal.ofReal
      |PublicKeys.flexValue hh S T z (w.win z) (u.plan z)| := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let B := Disclosure.tagged u w.win (PublicKeys.tagged S.fill w T)
  have fast := Disclosure.flex_fast pq (PublicKeys.flex_fast pq ready S.fill w) u w.win
  apply Negligible.mono (flex_paid (hh := hh) pm pq room ok pr sec
    (FrontierBound.poly pq d) v fast ?_)
  · intro z
    rw [Phase.Private.flex_eq,magnitude,flex_narrow_value w v u T (fits z)]
  intro z j bit ω
  have run := Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer B j.val z (Derived.tags x))
    (fun x ↦ Actor.tagged_limit (fix B j.val) z (Derived.tags x)) (v.win z) bit ω
  simp only [B,Disclosure.flex_player,PublicKeys.flex_player] at run ⊢
  intro i hit
  exact VisibleRoute.Narrow.budget _ _ _ _ _ (fun x ↦ flexPlayer T j.val z (Derived.tags x))
    _ (fits z) run (all z j bit ω) hit

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_narrow (ready : RawFast q A)
    (fits : ∀ z, VisibleRoute.Narrow.Fits (v.win z) (w.win z) d (u.plan z))
    (all : ∀ z (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        Data.unchanged
        (fun _ ↦ Redact.player (S.fill z) (u.plan z) (rawPlayer q A j.val z)) (w.win z) bit ω
      ∀ i : Slot (q z), Screen.Accept (w.win z) i.val t →
        Cuts.Full (Varying.positive q z) (w.win z) i t) :
    Negligible fun z ↦ ENNReal.ofReal
      |PublicKeys.rawValue hh S q A z (w.win z) (u.plan z)| := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let B := Disclosure.original u w.win (PublicKeys.original S.fill w A)
  have fast := Disclosure.raw_fast pq (PublicKeys.raw_fast pq ready S.fill w) u w.win
  apply Negligible.mono (raw_paid (hh := hh) pm pq room ok pr sec out
    (FrontierBound.poly pq d) v fast ?_)
  · intro z
    rw [Phase.Private.raw_eq,magnitude,raw_narrow_value w v u A (fits z)]
  intro z j bit ω
  have run := Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
    (fun _ ↦ rawPlayer q B j.val z)
    (fun _ ↦ Actor.originals_limit q (fix B j.val) z) (v.win z) bit ω
  simp only [B,Disclosure.raw_player,PublicKeys.raw_player] at run ⊢
  intro i hit
  exact VisibleRoute.Narrow.budget _ _ _ _ _ (fun _ ↦ rawPlayer q A j.val z)
    _ (fits z) run (all z j bit ω) hit

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
