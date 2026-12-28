module

public import Proofs.BeeKEM.PPT.Frontier.CopyStep
public import Proofs.BeeKEM.PPT.Frontier.CopyAux

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Neighborhood (Coord)
open Lottery.Retry (mean)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

variable (S : Setup P bits) (D : Phase.Private.Original P bits m σ r)
    (q : Nat → Nat) (b : Bool) (z k : Nat) (c : Coord (m z) (q z))

def runBit (d : Nat) (t : Fin (Phase.Private.count r z))
    (s u : Plain.Tapes P bits m q (Varying.height q) z) : ℝ :=
  if replay (D z t).value (Varying.positive q z) c (S.e z) (S.fill z)
    k (S.pad z) b d s u then 1 else 0

noncomputable def runMean (d : Nat) : ℝ :=
  mean fun t ↦ mean fun j ↦ mean fun l ↦
    runBit S D q b z k c d t (Training.side S m q z j) (Training.side S m q z l)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem joint_avg :
    (mean fun t ↦ mean fun j ↦ mean fun l ↦ mean fun i ↦
      runBit S D q b z k c (finSumFinEquiv c).val t
        (put (Training.side S m q z j) (location (Varying.positive q z) c) (pairAt S z i))
        (Training.side S m q z l)) = runMean S D q b z k c (finSumFinEquiv c).val := by
  refine congrArg mean (funext fun t ↦ ?_)
  refine Eq.trans ?_ (put_mean S m q z (location (Varying.positive q z) c)
    (fun s ↦ mean fun l ↦ runBit S D q b z k c (finSumFinEquiv c).val t s
      (Training.side S m q z l)))
  exact congrArg mean (funext fun j ↦ Phase.Learning.mean_switch _)

theorem product_avg :
    (mean fun t ↦ mean fun j ↦ mean fun l ↦ mean fun i ↦ mean fun i' ↦
      runBit S D q b z k c (finSumFinEquiv c).val t
        (put (Training.side S m q z j) (location (Varying.positive q z) c)
          ((pairAt S z i).1,(pairAt S z i').2))
        (Training.side S m q z l)) = runMean S D q b z k c ((finSumFinEquiv c).val + 1) := by
  let a := location (Varying.positive q z) c
  refine congrArg mean (funext fun t ↦ ?_)
  let F := runBit S D q b z k c ((finSumFinEquiv c).val + 1) t
  refine Eq.trans ?_ (put_mean S m q z a (fun s ↦ mean fun l ↦ F s (Training.side S m q z l)))
  refine congrArg mean (funext fun j ↦ ?_)
  rw [Phase.Learning.mean_switch]
  refine congrArg mean (funext fun i ↦ ?_)
  refine Eq.trans ?_ (put_mean S m q z a (F (put (Training.side S m q z j) a (pairAt S z i))))
  refine congrArg mean (funext fun l ↦ congrArg mean (funext fun i' ↦ ?_))
  unfold F a runBit
  rw [step _ _ _ _ _ _ _ _ _ _ (pairAt S z i) (pairAt S z i') (Nat.lt_succ_self _)
    (Training.side_valid S m q z j) (S.pointwise z _)]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
