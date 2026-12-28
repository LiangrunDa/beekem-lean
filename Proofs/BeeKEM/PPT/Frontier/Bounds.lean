module

public import Proofs.BeeKEM.PPT.Frontier.Calibration
public import Proofs.BeeKEM.PPT.Frontier.StageTime
public import Proofs.BeeKEM.PPT.Indexed
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Computability.Probabilistic.UniformNat

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

theorem clock {q : Nat → Nat} (pq : PolyBound q) :
    ∃ bound, ComputableInPolyTime bound encUnary encUnary ∧ ∀ z, q z + 2 ≤ bound z := by
  obtain ⟨d,m,h⟩ := pq.add (PolyBound.const 2)
  have p : PolynomiallyBounded (fun z ↦ q z + 2) := ⟨d, Filter.eventually_atTop.mpr ⟨m,h⟩⟩
  obtain ⟨c,e,hce⟩ := polynomiallyBounded_iff_le.mp p
  exact ⟨_, show ComputableInPolyTime (fun z ↦ c * (z+1)^e) encUnary encUnary by fun_prop, hce⟩

theorem window_small {q bound : Nat → Nat} {g : Bool → Nat → Nat → PMF Bool}
    (le : ∀ z, q z + 2 ≤ bound z)
    (small : ∃ ε : Nat → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k, k ≤ bound z → Cslib.Crypto.Game.advantage (g true z k) (g false z k) ≤ ε z) :
    WindowSmall q (fun z k ↦ |(g true z k true).toReal - (g false z k true).toReal|) := by
  obtain ⟨ε,h,ok⟩ := small
  refine ⟨fun z ↦ ε z, ?_, fun z k _ hk ↦ ?_⟩
  · simpa only [ENNReal.coe_nnreal_eq] using (negligible_iff ε).mp h
  · have sub := NNReal.coe_le_coe.mpr (ok z k (hk.trans (le z)))
    rwa [Cslib.Crypto.Game.coe_advantage, Cslib.Crypto.Game.coe_succProbability,
      Cslib.Crypto.Game.coe_succProbability] at sub

variable {σ : Type} {state : σ ↪ Word} {q : Nat → Nat}
    {A : Nat → Nat → Stage σ} {ok : Nat → Word → Bool} {send : Nat → Word → PMF Word}

def reference (enc : Nat → Word → ProbComp Word) (A : Nat → Nat → Stage σ)
    (b : Bool) (z k : Nat) : ProbComp Bool := do
  let p ← (A z k).choose []
  let c ← enc z (p.1.select b)
  (A z k).guess p.2 c

variable {enc : Nat → Word → ProbComp Word}

theorem reference_time (ha : StageTime state A) (hc : IsPPT encBits enc) (b : Bool) :
    IsPPTOn (encProd encUnary encUnary) encBool (fun x ↦ reference enc A b x.1 x.2) := by
  have first := ha.first
  have last := ha.last
  have localEnc := hc.on
  cases b <;> simp only [reference, MessagePair.select, Bool.cond_true, Bool.cond_false] <;>
    realize_ppt

theorem reference_law (legal : ∀ z k, Legal (ok z) (A z k))
    (law : ∀ z w, ok z w = true → ProbComp.eval (enc z w) = send z w) (b : Bool) (z k : Nat) :
    ProbComp.eval (reference enc A b z k) = play (ok z) (send z) (A z k) b := by
  simp only [reference, ProbComp.eval_bind, play]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun p hp ↦ ?_
  have same := (Bool.and_eq_true _ _).mp (legal z k p hp)
  rw [ite_eq_left (legal z k p hp), law z _ (by cases b; exact same.1; exact same.2)]

theorem cpa_uniform (secure : CPA ok send) (pq : PolyBound q)
    (hc : IsPPT encBits enc) (law : ∀ z w, ok z w = true → ProbComp.eval (enc z w) = send z w)
    (ha : StageTime state A) (legal : ∀ z k, Legal (ok z) (A z k)) :
    WindowSmall q (fun z k ↦ |(play (ok z) (send z) (A z k) true true).toReal -
      (play (ok z) (send z) (A z k) false true).toReal|) := by
  obtain ⟨bound,hb,le⟩ := clock pq
  let ref := reference enc A
  let B := fun z ↦ calibrate (bound z) (fun b ↦ ref b z) (A z)
  have time := calibrate_time (ref := ref) hb (reference_time ha hc) ha
  have small := secure (Nat × σ) (encProd encUnary state) B time
  have scaled := small.polynomiallyBounded_mul
    (dyadicSize_polynomiallyBounded.comp hb.polynomiallyBounded)
  apply window_small (g := fun b z k ↦ play (ok z) (send z) (A z k) b) le
  refine ⟨_, scaled.sqrt, fun z k hk ↦ NNReal.le_sqrt_iff_sq_le.mpr ?_⟩
  exact calibrate_sq (bound z) (ok z) (send z) (fun b ↦ ref b z) (A z) (legal z)
    (fun b k ↦ reference_law legal law b z k) hk

end Proofs.BeeKEM.Security.PPT.Frontier
