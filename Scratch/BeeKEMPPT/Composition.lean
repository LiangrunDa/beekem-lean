import Proofs.BeeKEM.PPT.Frontier.PolarGains
import Proofs.BeeKEM.PPT.Frontier.AfterFinal

namespace BeeKEM.Composition

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Proofs.BeeKEM.Security.PPT
open Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.PPT.Frontier.Fields
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.Retry (mean)
open MeasureTheory IdealSecret SingleChallenge Batch.Path Classical

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Tagged P bits m q σ r}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z}

theorem signed (S : Setup P bits) (T : Tagged P bits m q σ r) (z k : Nat) :
    totalFlex (Varying.positive q) S T z k -
      After.missed S T (Records.Digits.full m q r) z k =
    let u := Oracle.RandomBits.clipped q z k
    mean fun a ↦ ∑ i : Wide.Slot (q z), diff fun b ↦
      mean fun j : Training.Draws S m q z ↦
        let t := Training.actual S true (Training.flexActors (fun _ ↦ T)) z u a i b j
        if Screen.Accept u i.val t ∧ (Records.Digits.full m q r) z u a i t
        then (1 : ℝ) else 0 := by
  let U := fun _ : Nat ↦ T
  let X := fun z k (a : Fin (count r z)) ↦ flexPlayer (U k) a.val z
  let C := Records.Digits.full m q r
  let u := Oracle.RandomBits.clipped q z k
  have eq := Moving.total_diff S (Notice.transform S m q) X
    (fun v w a ↦ Select.Meter.Actor.tagged_limit (Phase.Private.fix (U w) a.val) v) C z u
  refine (congrArg (fun y : ℝ ↦ y - After.missed S T C z k)
    (congrFun (congrFun (Moving.flex_total S U) z) k).symm).trans ?_
  exact eq.trans (Polar.gains S U C z u)

theorem assemble (p : Inputs S W m q r)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError)
    (separated : UniformSmall (Residual.magnitude (Levels.Family.cut q fun z u ↦
      mean fun a ↦ ∑ i : Wide.Slot (q z), diff fun b ↦
        mean fun j : Training.Draws S m q z ↦
          let t := Training.actual S true (Training.flexActors (fun _ ↦ T)) z u a i b j
          if Screen.Accept u i.val t ∧ (Records.Digits.full m q r) z u a i t
          then (1 : ℝ) else 0)))
    (other : UniformSmall (Residual.magnitude (After.missed S T (Records.Digits.full m q r)))) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have near : Residual.Close (totalFlex (Varying.positive q) S T)
      (After.missed S T (Records.Digits.full m q r)) := by
    unfold Residual.Close
    simp only [signed]
    exact separated
  rw [HeightGuard.iff_ki room err p,
    Levels.Family.flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T,
    Phase.Private.flex_eq]
  exact near.iff_small.mpr other

end BeeKEM.Composition
