module

public import Scratch.BeeKEMPPT.Research.fresh_machine.MovingTables

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

def Within (n : ℕ) (p w : Path) : Prop := w.length = n ∧ Follows p w

def movingCost (h q : ℕ) (c : Potential) (w : Path) := 2*c w + 2*h*(2/(q:ℝ))

variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X]

theorem moving_read (n V q h : ℕ) (S : Potential) (F C : ℕ → Potential)
    (x : Path → D → ℕ → ℝ) (μ : ℕ → Path → Path → X → ℝ)
    (f : ℕ → Path → X → ℝ)
    {t ε : ℝ} (hq : 0 < q) (ht : 0 ≤ t)
    (score : ∀ i < n, Oriented n i S (F i) ε)
    (slow : ∀ w : Path, w.length = n → ∀ d, Slow n V (x w d))
    (unit : ∀ i < n, ∀ p : Path, p.length = i → ∀ k, |f i p k| ≤ 1)
    (draw : ∀ i < n, ∀ p : Path, p.length = i →
      Draws (fun w d ↦ x w d i) (Within n p) (μ i p) h)
    (link : ∀ i < n, ∀ p : Path, p.length = i → ∀ w : Path, Within n p w →
      CircuitCost (F i w) (meanOf (μ i p w) (f i p)) (C i w)) :
    n*t*(ε*levelMean S n) ≤
      Fintype.card D*(2*((V+1)*q+1))*log ((n:ℝ)+1) + n*(t^2/2) +
        t*(∑ i ∈ range n, levelMean (movingCost h q (C i)) n) := by
  classical
  let code := fun w ↦ motionCode n V q (x w)
  let found := fun p k ↦ ∃ w : Path, Within n p w ∧ code w = k
  let a := fun i p k ↦ if u : found p k
    then meanOf (μ i p (Classical.choose u)) (f i p) else 0
  have bound (i : ℕ) (hi : i < n) (p : Path) (hp : p.length = i) (k : MotionCode D n V q) :
      a i p k ∈ Set.Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    unfold a
    split
    · next u =>
      exact draw_unit ((draw i hi p hp).1 _ (Classical.choose_spec u).1) (unit i hi p hp)
    · norm_num
  rw [← code_price (D := D)]
  refine (advice_read n S F _ a ht score (slot_simplex code n) bound).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ ht
  refine sum_le_sum ?_
  intro i hmem
  have hi := mem_range.mp hmem
  rw [← canonical_prefix n (movingCost h q (C i)) hi.le]
  refine level_order _ _ _ ?_
  intro p hp
  rw [remainder,← pulse_symbol]
  refine pulse_dominated (by omega) ?_
  intro w hw follows
  have here : Within n p w := ⟨hw,follows⟩
  have u : found p (code w) := ⟨w,here,rfl⟩
  have there := Classical.choose_spec u
  have near := code_close hq hi (slow w hw) (slow _ there.1.1) there.2.symm
  have a1 := cost_bound (link i hi p hp w here)
  have a2 := draw_stability (draw i hi p hp) (unit i hi p hp) here there.1
    (show 0 ≤ 2/(q:ℝ) by positivity) near
  unfold a
  rw [dite_eq_left u]
  exact (abs_sub_le _ _ _).trans (add_le_add a1 a2)

end
end BeeKEM.GateFlow
