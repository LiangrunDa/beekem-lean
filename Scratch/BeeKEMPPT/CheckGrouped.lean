module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformGrouped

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

example (client : FlexClient (channel S W m) W T)
    (c : Nat → Nat → Nat) (e : Nat) (R : Finset Nat)
    (hc : Grouped.Efficient c)
    (cap : ∀ᶠ z in Filter.atTop, ∀ d, d < q z+1 → ∀ u, u < m z+1 → c d u ∈ R)
    (cost : ∀ᶠ z in Filter.atTop, Grouped.Budget S T c e R z) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (fun z k ↦
      let w := Oracle.RandomBits.clipped q z k
      Grouped.score S T c R z w (fun _ _ ↦ True) -
        ∑ J ∈ R.powerset, Grouped.score S T c J z w (fun i t ↦
          J = R.filter (fun x ↦ Cuts.Full (Varying.positive q z) w i
            (ScreenLog.masked (Grouped.mask c w {x}) t))))) :=
  client.grouped_iff box hk se room err hc cap cost

example (client : FlexClient (channel S W m) W T)
    (few : ∀ᶠ z in Filter.atTop, m z ≤ 1) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (fun z k ↦
      let w := Oracle.RandomBits.clipped q z k
      let E := fun (n : Nat) (i : Wide.Slot (q z)) (t : Transcript (User (m z))) ↦
        ∃ x : User (m z), x.val = n ∧ Sum.inl x ∈ TracePlan.roster i t ∧ x ∈ LeafChoice.blocked w t
      let C := fun (_ : Nat) (x : Nat) ↦ x
      let R : Finset Nat := {0,1}
      (Grouped.score S T C R z w (E 0) - Grouped.score S T C (R.erase 0) z w (E 0)) +
      (Grouped.score S T C R z w (E 1) - Grouped.score S T C (R.erase 1) z w (E 1)))) :=
  client.duo_iff box hk se room err few

example (few : ∀ᶠ z in Filter.atTop, m z ≤ 1) (a : Machine.Program) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
      UniformSmall (Residual.magnitude
        (Grouped.pairGap S (Machine.tagged a (channel S W m) W q r))) :=
  Machine.duo_iff box hk se room err a few

end BeeKEMUniformGrouped
