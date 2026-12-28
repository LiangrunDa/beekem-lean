module

public import Proofs.BeeKEM.PPT.Frontier.GaugeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Gauge

open Cslib Cslib.Probability Cslib.Crypto
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.Retry (mean mean_const)
open Copies (pairAt toss_mean)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

private theorem tape_first {l m n : Nat} (g : Fin l → Fin m → Fin n → ℝ) :
    (mean fun i ↦ mean fun j ↦ mean fun t ↦ g i j t) =
      mean fun t ↦ mean fun i ↦ mean fun j ↦ g i j t := by
  rw [Phase.Learning.mean_switch (fun t i ↦ mean fun j ↦ g i j t)]
  exact congrArg mean (funext fun i ↦ Phase.Learning.mean_switch (g i))

private theorem run_mean (p : Inputs S W m q r) (N : Nat → Nat) (f : Tally.Reader)
    (z k : Nat) (b : Bool) :
    ((draw p b z >>= run N f z k).eval true).toReal =
      mean fun t : Fin (Phase.Private.count N z) ↦ mean fun i ↦ mean fun j ↦
        Tally.point (f (((z,k),pairCode S W z
          ((pairAt S z i).1,(pairAt S z (if b then i else j)).2)),Fields.toss t)) := by
  rw [← tape_first]
  simp only [draw, run, ProbComp.eval_bind, BitString.eval_sampleList, ← toss_eq,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, toss_mean, p.good.keys z,
    pairAt, Fields.toss, pairCode, Tally.point, PMF.pure_apply, apply_ite ENNReal.toReal]
  cases b <;> simp

theorem run_gap (p : Inputs S W m q r) (N : Nat → Nat) (f : Tally.Reader) (z k : Nat) :
    (Cslib.Crypto.Game.advantage (draw p true z >>= run N f z k).eval
      (draw p false z >>= run N f z k).eval : ℝ) = |Tally.gap S W N f z k| := by
  have pos : 0 < 2 ^ (S.pairs z).length := by positivity
  rw [Cslib.Crypto.Game.coe_advantage, Cslib.Crypto.Game.coe_succProbability,
    Cslib.Crypto.Game.coe_succProbability, run_mean, run_mean, Tally.gap_eq]
  simp only [ite_true, Bool.false_eq_true, ite_false, mean_const pos]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Gauge
