module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformPivot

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

open MeasureTheory IdealSecret SingleChallenge
open Lottery.Retry (mean)
open Pieces (cross)

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A) (e j : Nat) :
    RawBound hh S A q (fun z k ↦ ENNReal.ofReal
      (∑ u ∈ Finset.range (q z+1), ∑ v ∈ Finset.range (clipped q z k),
        mean fun a : Fin (Phase.Private.count r z) ↦ 2 *
          (law (Wide.draws (S.S z) (m z) (q z) (Varying.height q z)) (uniform (bits z))).real
            (cross (q := q) e (fun z ↦ (z+1)^j) (Varying.positive q) S z (clipped q z k)
              Data.unchanged (fun _ ↦ rawPlayer q A a.val z) u v))) :=
  act.cross_bound box hk se out ph room err e j

example (act : FlexClient (channel S W m) W T) (e j : Nat) :
    FlexBound hh S T (fun z k ↦ ENNReal.ofReal
      (∑ u ∈ Finset.range (q z+1), ∑ v ∈ Finset.range (clipped q z k),
        mean fun a : Fin (Phase.Private.count r z) ↦ 2 *
          (law (Wide.draws (S.S z) (m z) (q z) (Varying.height q z)) (uniform (bits z))).real
            (cross e (fun z ↦ (z+1)^j) (Varying.positive q) S z (clipped q z k)
              (Derived.transform (S.enc z) (S.decode z)) (flexPlayer T a.val z) u v))) :=
  act.cross_bound box hk se ph room err e j

end BeeKEMUniformPivot
