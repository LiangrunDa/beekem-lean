module

public import Proofs.BeeKEM.PPT.Frontier.Stage
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto
open scoped NNReal

variable {σ : Type} (bound : ℕ) (ok : Word → Bool) (send : Word → PMF Word)
    (ref : Bool → Nat → ProbComp Bool) (A : Nat → Stage σ)
    (legal : ∀ k, Legal ok (A k))
    (law : ∀ b k, ProbComp.eval (ref b k) = play ok send (A k) b)

include legal law

theorem play_calibrate (b : Bool) :
    play ok send (calibrate bound ref A) b =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (dyadicSize bound))).bind fun i ↦
        ProbComp.eval (calibratedTest (ref true i.val) (ref false i.val) (ref b i.val)) := by
  simp only [play, calibrate, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_apply]
  apply congrArg (PMF.bind _)
  funext i
  simp only [calibratedTest, ProbComp.eval_bind, ProbComp.eval_map]
  rw [law b i.val, play]
  simp only [PMF.map_bind]
  conv_rhs => rw [PMF.bind_comm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun p hp ↦ ?_
  simp only [legal i.val p hp, ite_true, PMF.map_bind]
  rw [PMF.bind_comm]

theorem calibrate_eq :
    Cslib.Crypto.Game.advantage (play ok send (calibrate bound ref A) true)
      (play ok send (calibrate bound ref A) false) =
      (∑ i : Fin (dyadicSize bound),
        Cslib.Crypto.Game.advantage (play ok send (A i.val) true) (play ok send (A i.val) false) ^ 2) /
        dyadicSize bound := by
  have gap := fun i : Fin (dyadicSize bound) ↦
    calibratedTest_gap (ref true i.val) (ref false i.val)
  apply NNReal.eq
  rw [Cslib.Crypto.Game.coe_advantage, play_calibrate bound ok send ref A legal law,
    play_calibrate bound ok send ref A legal law]
  simp only [Cslib.Crypto.Game.succProbability_uniform, NNReal.coe_div, NNReal.coe_sum, NNReal.coe_pow,
    NNReal.coe_natCast, Cslib.Crypto.Game.coe_succProbability, Fintype.card_fin, ← sub_div,
    ← Finset.sum_sub_distrib, gap, law]
  exact abs_of_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
    (Nat.cast_nonneg _))

theorem calibrate_sq {k : ℕ} (le : k ≤ bound) :
    Cslib.Crypto.Game.advantage (play ok send (A k) true) (play ok send (A k) false) ^ 2 ≤
      dyadicSize bound * Cslib.Crypto.Game.advantage (play ok send (calibrate bound ref A) true)
        (play ok send (calibrate bound ref A) false) := by
  have pos : (0 : ℝ≥0) < dyadicSize bound := by exact_mod_cast dyadicSize_pos bound
  rw [calibrate_eq bound ok send ref A legal law, mul_div_cancel₀ _ pos.ne']
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg
    (Cslib.Crypto.Game.advantage (play ok send (A i.val) true) (play ok send (A i.val) false)))
    (Finset.mem_univ (⟨k, le.trans_lt (lt_dyadicSize bound)⟩ : Fin (dyadicSize bound)))

end Proofs.BeeKEM.Security.PPT.Frontier
