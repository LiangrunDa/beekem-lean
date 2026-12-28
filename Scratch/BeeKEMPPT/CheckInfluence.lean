module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformInfluence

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

open Levels.Online Classical Batch.Path

example (client : FlexClient (channel S W m) W T) (d : Nat) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (fun z k ↦
      let w := Oracle.RandomBits.clipped q z k
      let R := Finset.range (q z+1)
      ∑ i : Wide.Slot (q z), Lottery.Retry.mean fun j : Training.Draws S m q z ↦
        ∑ l ∈ (Influence.pool S T z w i j).filter
          (fun l ↦ Screen.Accept w i.val (Influence.finish S m q z w i j l)),
          let t := Influence.finish S m q z w i j l
          let f := Influence.weight S T z w i j l
          f R - Influence.partialSum f R (Influence.domain m q z w i t) d)) :=
  client.influence_iff box hk se room err d

example (client : FlexClient (channel S W m) W T) (d : Nat)
    (ok : ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 →
      ∀ i j, ∀ l ∈ Influence.pool S T z k i j,
        let t := Influence.finish S m q z k i j l
        let R := Finset.range (q z+1)
        let f := Influence.weight S T z k i j l
        Screen.Accept k i.val t → ∃ G : Finset Nat, G.card ≤ d ∧
          (∀ x ∈ G, Polar.high m q z k {x} i t) ∧ ∀ x ∈ R, Census.Asks x l → x ∉ G →
            ∀ J ⊆ R, f (insert x J) = f J) :
    FlexSecure hh S T :=
  client.secure_of_influence box hk se room err (d := d) ok

example (client : FlexClient (channel S W m) W T)
    (ok : ∀ e, ∃ (d : Nat) (ε : Nat → ℝ), Accuracy e (fun z _ ↦ ENNReal.ofReal (ε z)) ∧
      ∀ᶠ z in Filter.atTop, 0 ≤ ε z ∧ Influence.Relative S T d z (ε z)) :
    FlexSecure hh S T :=
  client.secure_of_approaches box hk se room err ok

example (a : Machine.Program) (d : Nat) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
      UniformSmall (Residual.magnitude
        (Influence.discrepancy S (Machine.tagged a (channel S W m) W q r) d)) :=
  Machine.influence_iff box hk se room err a d

end BeeKEMUniformInfluence
