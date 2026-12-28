module

public import Proofs.BeeKEM.Security.VisibleRouteGuard

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)
open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Private.Window
open Attention (mass)
open Transfer.Supported.UniformTests.Certificates.Local
open Transfer.Supported.Typical.Balance

namespace Wallet

open FrontierBound
open Pinned (Schedule)
open Agreement

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {d : Nat}
    {u : Many.Test m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (pm : PolyBound m) (pq : PolyBound q)

variable {reveal : Bool} (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)
    (ph : PolyBound h) (small : Negligible S.honestError)

namespace Guard
open ByRequest.Static
open ByRequest.Static.Shape
include pm pq room ok

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_group (x : Shape.Profile m q)
    (tests : ∀ J : Shape.Curve m q, High J →
      Transfer.FlexTarget hh S (filtered (witness J))) :
    Transfer.FlexPass hh S (screen pm pq (exactly pm pq (Shape.always x))) := by
  intro C w hit
  apply Shape.cut _ (fun z ↦ Shape.bill (x z))
  · intro b
    have pass := flex_prices (hh := hh) pm pq room ok (Limit.power b) sec
    exact pass.on pm pq ok.bits C w hit (fun z ↦ Shape.bill (x z) ≤ z^b)
      (fun _ le _ good ↦ Shape.under pm pq le good.1)
  intro R grow
  have start := flex_prices (hh := hh) pm pq room ok (PolyBound.const 0) sec
  have pass := start.restrict pm pq ok.bits (Guard.reveal pm pq (Shape.tail x R))
    (tests _ (Shape.high x grow))
  exact pass.on pm pq ok.bits C w hit (fun z ↦ z^(R z) < Shape.bill (x z))
    (fun z lt _ good ↦ ⟨Shape.same pm pq (by simp only [Shape.tail,Shape.always,ite_eq_left lt]) good.1,good.2⟩)

theorem flex_pass (tests : ∀ J : Shape.Curve m q, High J →
    Transfer.FlexTarget hh S (filtered (witness J))) :
    Transfer.FlexPass hh S (screen pm pq (fullCheck pm pq)) :=
  (parts pm pq).flex_pass pq fun j ↦
    flex_group pm pq room ok sec (decode pm pq j) tests

theorem flex_base (denied : Transfer.FlexTarget hh S (filtered (CountTests.denied m q)))
    (tests : ∀ J : Shape.Curve m q, High J →
      Transfer.FlexTarget hh S (filtered (witness J))) (C : FlexCase P bits m q) :
    UniformSmall (flexKI S hh (VisibleRoute.flex C.player)) :=
  Wallet.flex_reduce pm pq ok.bits (flex_pass pm pq room ok sec tests)
    (inc pm pq) (sub.flex pq denied) C

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_group (x : Shape.Profile m q)
    (tests : ∀ J : Shape.Curve m q, High J →
      Transfer.RawTarget hh S (filtered (witness J))) :
    Transfer.RawPass hh S (screen pm pq (exactly pm pq (Shape.always x))) := by
  intro C w hit
  apply Shape.cut _ (fun z ↦ Shape.bill (x z))
  · intro b
    have pass := raw_prices (hh := hh) pm pq room ok (Limit.power b) sec out
    exact pass.on pm pq ok.bits C w hit (fun z ↦ Shape.bill (x z) ≤ z^b)
      (fun _ le _ good ↦ Shape.under pm pq le good.1)
  intro R grow
  have start := raw_prices (hh := hh) pm pq room ok (PolyBound.const 0) sec out
  have pass := start.restrict pm pq ok.bits (Guard.reveal pm pq (Shape.tail x R))
    (tests _ (Shape.high x grow))
  exact pass.on pm pq ok.bits C w hit (fun z ↦ z^(R z) < Shape.bill (x z))
    (fun z lt _ good ↦ ⟨Shape.same pm pq (by simp only [Shape.tail,Shape.always,ite_eq_left lt]) good.1,good.2⟩)

theorem raw_pass (tests : ∀ J : Shape.Curve m q, High J →
    Transfer.RawTarget hh S (filtered (witness J))) :
    Transfer.RawPass hh S (screen pm pq (fullCheck pm pq)) :=
  (parts pm pq).raw_pass pq fun j ↦
    raw_group pm pq room ok sec out (decode pm pq j) tests

theorem raw_base (denied : Transfer.RawTarget hh S (filtered (CountTests.denied m q)))
    (tests : ∀ J : Shape.Curve m q, High J →
      Transfer.RawTarget hh S (filtered (witness J))) (C : RawCase P bits m q) :
    UniformSmall (rawKI S hh (VisibleRoute.raw C.player) q) :=
  Wallet.raw_reduce pm pq ok.bits (raw_pass pm pq room ok sec out tests)
    (inc pm pq) (sub.raw pq denied) C

end

end Guard

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
