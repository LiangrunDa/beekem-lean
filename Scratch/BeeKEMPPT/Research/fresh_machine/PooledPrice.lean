module

public import Scratch.BeeKEMPPT.Research.fresh_machine.PooledOrder

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Function Real

noncomputable section

variable {I X : Type} [Fintype X]

def combined (s : Finset I) (p : I → X → ℝ) (x : X) := ∑ i ∈ s, p i x

omit [Fintype X] in
theorem combined_nn {s : Finset I} {p : I → X → ℝ} (hp : ∀ i ∈ s, ∀ x, 0 ≤ p i x)
    (x : X) : 0 ≤ combined s p x := sum_nonneg fun i hi ↦ hp i hi x

omit [Fintype X] in
theorem combined_dominates {s : Finset I} {p : I → X → ℝ} (hp : ∀ i ∈ s, ∀ x, 0 ≤ p i x)
    {i : I} (hi : i ∈ s) (x : X) : p i x ≤ combined s p x :=
  single_le_sum (fun j hj ↦ hp j hj x) hi

theorem sum_divergence (s : Finset I) (p : I → X → ℝ) (q : X → ℝ) :
    ∑ i ∈ s, divergence (p i) q = -(∑ i ∈ s, lawEntropy (p i)) -
      meanOf (combined s p) (fun x ↦ log (q x)) := by
  simp only [divergence,lawEntropy,meanOf,combined,sum_sub_distrib,sum_neg_distrib,neg_neg,
    sum_mul]
  rw [sum_comm (s := (univ : Finset X)) (t := s)]

variable {L A E : Type} [LinearOrder L] [Fintype L] [Fintype A] [DecidableEq A]
  [Fintype E] [DecidableEq E] [Nonempty E]

def excess (s : Finset I) (p : I → (L → E) → ℝ) (g : L → (L → E) → A) :=
  tabCost (combined s p) g - ∑ i ∈ s, lawEntropy (p i)

omit [Nonempty E] in
theorem fitted_excess {s : Finset I} {p : I → (L → E) → ℝ}
    (hp : ∀ i ∈ s, ∀ x, 0 ≤ p i x) (g : L → (L → E) → A) :
    ∑ i ∈ s, divergence (p i) (pooledLaw (combined s p) g) = excess s p g := by
  rw [sum_divergence,pooled_log g (combined_nn hp),excess]
  ring

omit [Fintype A] [Nonempty E] in
theorem pooled_support {s : Finset I} {p : I → (L → E) → ℝ}
    (hp : ∀ i ∈ s, ∀ x, 0 ≤ p i x) (g : L → (L → E) → A) {i : I} (hi : i ∈ s)
    (k : L → E) (h : pooledLaw (combined s p) g k = 0) : p i k = 0 := by
  rcases (hp i hi k).eq_or_lt with e|e
  · exact e.symm
  · exact ((pooled_positive g (combined_nn hp) (e.trans_le (combined_dominates hp hi k))).ne' h).elim

end
end BeeKEM.GateFlow
