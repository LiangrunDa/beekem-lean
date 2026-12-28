module

public import Proofs.BeeKEM.Security.VisibleRouteFullInside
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
include pm pq room ok pr

variable (w v : Schedule q) (u : Policy m)

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_screen (ready : FlexFast T)
    (fits : ∀ z, VisibleRoute.Narrow.Fits (v.win z) (w.win z) d (u.plan z)) :
    Negligible fun z ↦ ENNReal.ofReal
      |PublicKeys.flexValue hh S (FinalTests.tagged (fullCheck pm pq).test w.win T)
        z (w.win z) (u.plan z)| := by
  refine flex_narrow (hh := hh) (T := FinalTests.tagged (fullCheck pm pq).test w.win T) w v u pm pq room ok pr sec
    (FinalTests.flex_fast pq ready (fullCheck pm pq).test w.pos) fits ?_
  intro z j bit ω
  simp only [FinalTests.flex_player]
  exact full_inside (z := z) (k := w.win z) pm pq (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer T j.val z (Derived.tags x))
    (fun x ↦ Actor.tagged_limit (fix T j.val) z (Derived.tags x)) (S.fill z) (u.plan z) bit ω

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_screen (ready : RawFast q A)
    (fits : ∀ z, VisibleRoute.Narrow.Fits (v.win z) (w.win z) d (u.plan z)) :
    Negligible fun z ↦ ENNReal.ofReal
      |PublicKeys.rawValue hh S q (FinalTests.original (fullCheck pm pq).test w.win A)
        z (w.win z) (u.plan z)| := by
  refine raw_narrow (hh := hh) (A := FinalTests.original (fullCheck pm pq).test w.win A) w v u pm pq room ok pr sec out
    (FinalTests.raw_fast pq ready (fullCheck pm pq).test w.pos) fits ?_
  intro z j bit ω
  simp only [FinalTests.raw_player]
  exact full_inside (z := z) (k := w.win z) pm pq (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    Data.unchanged (fun _ ↦ rawPlayer q A j.val z)
    (fun _ ↦ Actor.originals_limit q (fix A j.val) z) (S.fill z) (u.plan z) bit ω

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
