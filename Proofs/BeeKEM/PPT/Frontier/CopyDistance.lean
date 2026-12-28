module

public import Proofs.BeeKEM.PPT.Frontier.CopyBody
public import Proofs.BeeKEM.PPT.Frontier.CopyReadout

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Copies

open MeasureTheory
open Training (side Draws)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {D : Phase.Private.Original P bits m σ r}
    {p : Inputs S W m q r}

theorem split_aux (S : Setup P bits) (m q r : Nat → Nat) (z : Nat)
    (g : Fin (2 ^ auxWidth S m q r z) → ℝ) :
    mean g = mean fun t ↦ mean fun j ↦ mean fun l ↦ g (auxIndex S m q r z t j l) := by
  refine (Extra.split r (Extra.width (Training.width S m q) (Training.width S m q)) z g).trans ?_
  exact congrArg mean (funext fun t ↦ Extra.split (Training.width S m q)
    (Training.width S m q) z _)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem distance (b : Boxes p) (out : Root S W) (client : RawClient (channel S W m) q D)
    (bit : Bool) :
    UniformSmall (Residual.magnitude (fun z k ↦
      rate S D q bit z (clipped q z k) 0 -
      rate S D q bit z (clipped q z k) (seats (m z) (q z)))) := by
  obtain ⟨f,fast,run⟩ := compiled b client bit
  have pm := bounded p.size.members
  have pq := bounded p.size.queries
  have tiny := root_product p out (auxWidth_time p) (cap_poly pm pq) f fast
  apply sum_window pm pq (rate S D q bit) tiny
  intro z k lo hi a
  obtain ⟨c,rfl⟩ := finSumFinEquiv.surjective a
  rw [replay_mean S D q bit z k c,replay_mean S D q bit z k c]
  apply le_of_eq
  apply congrArg abs
  apply congrArg₂ (· - ·)
  · refine (joint_avg S D q bit z k c).symm.trans ?_
    refine Eq.trans ?_ (split_aux S m q r z _).symm
    refine congrArg mean (funext fun t ↦ congrArg mean (funext fun j ↦
      congrArg mean (funext fun l ↦ congrArg mean (funext fun i ↦ ?_))))
    exact if_congr (congrArg (· = true) (run z k lo hi c t j l (pairAt S z i)).symm).to_iff rfl rfl
  · refine (product_avg S D q bit z k c).symm.trans ?_
    refine Eq.trans ?_ (split_aux S m q r z _).symm
    refine congrArg mean (funext fun t ↦ congrArg mean (funext fun j ↦
      congrArg mean (funext fun l ↦ congrArg mean (funext fun i ↦
        congrArg mean (funext fun w ↦ ?_)))))
    exact if_congr (congrArg (· = true)
      (run z k lo hi c t j l ((pairAt S z i).1,(pairAt S z w).2)).symm).to_iff rfl rfl

end Copies

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
