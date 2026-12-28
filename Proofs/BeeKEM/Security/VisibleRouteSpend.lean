module

public import Proofs.BeeKEM.Security.VisibleRouteMasked
public import Proofs.BeeKEM.Security.VisibleRouteNarrowFamily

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
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}

open Pinned (Schedule)
open ByRequest.Static
open scoped ENNReal

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (pr : PolyBound r)
open VisibleRoute.Narrow
variable {L : Nat → Nat}
include pm pq room ok pr

variable (w v : Schedule q) (u : Policy m)

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_spend (ready : FlexFast T) (pL : PolyBound L)
    (le : ∀ z, v.win z ≤ w.win z)
    (cap : ∀ z e x, min ((u.plan z) e x).value (w.win z) ≤ v.win z)
    (good : ∀ z (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        (Derived.transform (S.enc z) (S.decode z))
        (fun x ↦ Redact.player (S.fill z) (u.plan z) (flexPlayer T j.val z (Derived.tags x)))
        (w.win z) bit ω
      ∀ i : Slot (q z), Screen.Accept (w.win z) i.val t →
        let s := masked (u.plan z) t
        Cuts.Full (Varying.positive q z) (v.win z) i s ∧
          Cuts.price (Varying.positive q z) (v.win z) i s ≤ L z) :
    Negligible fun z ↦ ENNReal.ofReal
      |PublicKeys.flexValue hh S T z (w.win z) (u.plan z)| := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have fast := Disclosure.flex_fast pq (PublicKeys.flex_fast pq ready S.fill w) u w.win
  apply Negligible.mono (flex_paid (hh := hh) pm pq room ok pr sec pL v fast ?_)
  · intro z
    rw [Phase.Private.flex_eq,magnitude]
    unfold totalFlex Phase.Randomize.avg PublicKeys.flexValue
    simp only [Residual.flexTotal,Disclosure.flex_player,PublicKeys.flex_player,
      VisibleRoute.Narrow.flex_rate _ _ (v.pos z) (le z) (cap z),le_refl]
  intro z j bit ω
  simp only [Disclosure.flex_player,PublicKeys.flex_player,paid,Endpoint.run]
  intro i hit
  obtain ⟨mark,eq⟩ := exact_hit (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    (Derived.transform (S.enc z) (S.decode z)) ω (fun _ ↦ bit)
    (u.plan z) (flexPlayer T j.val z (Derived.tags ω.1))
    (S.fill z) (v.pos z) (le z) (cap z) hit
  rw [eq]
  exact good z j bit ω i mark

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_spend (ready : RawFast q A) (pL : PolyBound L)
    (le : ∀ z, v.win z ≤ w.win z)
    (cap : ∀ z e x, min ((u.plan z) e x).value (w.win z) ≤ v.win z)
    (good : ∀ z (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        Data.unchanged
        (fun _ ↦ Redact.player (S.fill z) (u.plan z) (rawPlayer q A j.val z))
        (w.win z) bit ω
      ∀ i : Slot (q z), Screen.Accept (w.win z) i.val t →
        let s := masked (u.plan z) t
        Cuts.Full (Varying.positive q z) (v.win z) i s ∧
          Cuts.price (Varying.positive q z) (v.win z) i s ≤ L z) :
    Negligible fun z ↦ ENNReal.ofReal
      |PublicKeys.rawValue hh S q A z (w.win z) (u.plan z)| := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have fast := Disclosure.raw_fast pq (PublicKeys.raw_fast pq ready S.fill w) u w.win
  apply Negligible.mono (raw_paid (hh := hh) pm pq room ok pr sec out pL v fast ?_)
  · intro z
    rw [Phase.Private.raw_eq,magnitude]
    unfold totalRaw Phase.Randomize.avg PublicKeys.rawValue
    simp only [Residual.rawTotal,Disclosure.raw_player,PublicKeys.raw_player,
      VisibleRoute.Narrow.raw_rate _ _ (v.pos z) (le z) (cap z),le_refl]
  intro z j bit ω
  simp only [Disclosure.raw_player,PublicKeys.raw_player,paid,Endpoint.run]
  intro i hit
  obtain ⟨mark,eq⟩ := exact_hit (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    Data.unchanged ω (fun _ ↦ bit)
    (u.plan z) (rawPlayer q A j.val z)
    (S.fill z) (v.pos z) (le z) (cap z) hit
  rw [eq]
  exact good z j bit ω i mark

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
