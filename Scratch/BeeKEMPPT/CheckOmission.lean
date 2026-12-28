module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformOmission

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

open Levels Levels.Online Classical Batch.Path

example (client : FlexClient (channel S W m) W T) (e d : Nat) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (fun z k ↦
      let w := Oracle.RandomBits.clipped q z k
      let R := Finset.range (q z+1)
      ∑ i : Wide.Slot (q z), Lottery.Retry.mean fun j : Training.Draws S m q z ↦
        ∑ l ∈ (Influence.pool S T z w i j).filter
          (fun l ↦ Screen.Accept w i.val (Influence.finish S m q z w i j l)),
          let t := Influence.finish S m q z w i j l
          let f := Influence.weight S T z w i j l
          let C := Omission.can (Varying.positive q z) e w i t
          f R - ∑ n ∈ Finset.range (d+1), ∑ D ∈ R.powersetCard n, ∑ B ∈ D.powerset,
            (-1 : ℝ) ^ B.card * (if C ((R \ D) ∪ B) then f (R \ D) else 0))) :=
  client.omission_iff box hk se room err e d

example (client : FlexClient (channel S W m) W T) (e d : Nat)
    (budget : ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 →
      ∀ i j, ∀ l ∈ Omission.rated S T z k i j,
        let t := Influence.finish S m q z k i j l
        let D := Influence.domain m q z k i t
        let f := Influence.weight S T z k i j l
        (∃ J ⊆ D, (Finset.range (q z+1) \ J).card ≤ d ∧ f J ≠ 0) →
          RunBook.price (Varying.positive q z) k i (ScreenLog.masked (Polar.mask _ k D) t) ≤ e) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (fun z k ↦
      let w := Oracle.RandomBits.clipped q z k
      let R := Finset.range (q z+1)
      ∑ i : Wide.Slot (q z), Lottery.Retry.mean fun j : Training.Draws S m q z ↦
        ∑ l ∈ Omission.rated S T z w i j,
          let D := Influence.domain m q z w i (Influence.finish S m q z w i j l)
          let f := Influence.weight S T z w i j l
          f R - (if (R \ D).card ≤ d then f D else 0))) :=
  client.trimmed_iff box hk se room err (e := e) (d := d) budget

example (a : Machine.Program) (e d : Nat)
    (budget : ∀ᶠ z in Filter.atTop, Omission.Affordable S
      (Machine.tagged a (channel S W m) W q r) e d z)
    (stable : ∀ᶠ z in Filter.atTop, Omission.Stable S
      (Machine.tagged a (channel S W m) W q r) d z) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  Machine.secure_of_omissions box hk se room err a budget stable

end BeeKEMUniformOmission
