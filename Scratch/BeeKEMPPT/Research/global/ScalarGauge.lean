import Proofs.BeeKEM.PPT.Frontier.GaugeScore
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ScalarGauge

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

noncomputable def yes (x y : ProbComp Bool) :=
  calibratedTest x y (bitPredictor (fun i => if i then x else y))

theorem yes_prob (x y : ProbComp Bool) :
    Pr[yes x y] = 1/2 + 1/2 * (Pr[x] - Pr[y])^2 := by
  have h := bitPredictor_bias (fun i => if i then x else y) true
  simp only [beq_true, id_map', ite_true, Bool.false_eq_true, ite_false] at h
  rw [yes, probability_calibratedTest, h]
  ring

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits}
    {W : Wire P} {p : Inputs S W m q r}

noncomputable def test (x y : Distinguisher) : PPT.Test :=
  fun z w => (yes (x z w) (y z w)).eval

theorem time {x y : Distinguisher} (hx : IsPPT encBool x) (hy : IsPPT encBool y) :
    IsPPTTest (test x y) := by
  apply isPPTTest_eval.mpr
  have h1 := hx.on
  have h2 := hy.on
  unfold IsPPT
  realize_ppt [yes]

noncomputable def energy (d : PMF Word) (x y : Word → ProbComp Bool) : ℝ :=
  ∑' w, (d w).toReal * (Pr[x w] - Pr[y w]) ^ 2

private theorem law (d : PMF Word) (x y : Word → ProbComp Bool) :
    ((d.bind (fun w => (yes (x w) (y w)).eval)) true).toReal = 1/2 + 1/2 * energy d x y := by
  rw [Cslib.Probability.PMF.bind_apply_toReal_tsum]
  simp only [yes_prob]
  apply Cslib.Probability.PMF.tsum_toReal_mul_affine
  refine Cslib.Probability.PMF.summable_toReal_mul_of_abs_le d _ (C := 1) ?_
  intro w _
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  apply pow_le_one₀ (abs_nonneg _)
  simpa only [Game.coe_advantage, Game.coe_succProbability, NNReal.coe_one] using
    NNReal.coe_le_coe.mpr (Game.advantage_le_one (x w).eval (y w).eval)

theorem exact_score (p : Inputs S W m q r) (x y : Distinguisher) (z : Nat) :
    (Gauge.score p (test x y) z : ℝ) =
      |energy (Gauge.draw p true z).eval (x z) (y z) -
       energy (Gauge.draw p false z).eval (x z) (y z)| / 2 := by
  rw [Gauge.score, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  unfold test
  rw [law, law]
  rw [show ∀ a b : ℝ, 1/2 + 1/2*a - (1/2 + 1/2*b) = (a-b)/2 by intros; ring,
    abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem scalar_bound (p : Inputs S W m q r) (x y : Distinguisher) (z : Nat) :
    (∑' w, ((Gauge.draw p true z).eval w).toReal * (Pr[x z w] - Pr[y z w]))^2 ≤
      2 * (Gauge.score p (test x y) z : ℝ) +
        energy (Gauge.draw p false z).eval (x z) (y z) := by
  refine le_trans (Cslib.Probability.PMF.sq_tsum_toReal_mul_le (Gauge.draw p true z).eval
    (f := fun w => Pr[x z w] - Pr[y z w]) (C := 1) ?_) ?_
  · intro w _
    simpa only [Game.coe_advantage, Game.coe_succProbability, NNReal.coe_one] using
      NNReal.coe_le_coe.mpr (Game.advantage_le_one (x z w).eval (y z w).eval)
  · rw [exact_score]
    change energy (Gauge.draw p true z).eval (x z) (y z) ≤ _
    linarith only [le_abs_self
      (energy (Gauge.draw p true z).eval (x z) (y z) -
        energy (Gauge.draw p false z).eval (x z) (y z))]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ScalarGauge
