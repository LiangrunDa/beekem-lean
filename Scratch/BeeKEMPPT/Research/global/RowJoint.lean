import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Proofs.BeeKEM.RowJoint

open Finset

def keyB (u t : ℕ) : Prop := u ≤ t
def boxB (u t : ℕ) : Prop := u < t

theorem focus (u t : ℕ) : keyB u t ↔ boxB u (t+1) := by
  unfold keyB boxB
  omega

theorem single_break (u t : ℕ) : (keyB u t ∧ ¬ boxB u t) ↔ u = t := by
  unfold keyB boxB
  omega

theorem key_step (u t : ℕ) : (keyB u t ∧ ¬ keyB (u+1) t) ↔ u = t := by
  unfold keyB
  omega

theorem box_step (u t : ℕ) : (boxB u t ∧ ¬ boxB (u+1) t) ↔ u+1 = t := by
  unfold boxB
  omega

theorem start {r u : ℕ} (member : r ≤ u) : ¬ boxB u r := Nat.not_lt.mpr member

theorem next_focus {r u t : ℕ} (lo : r ≤ u)
    (filled : ℕ → Prop) (prev : ∀ i, r < i → i < t → filled i) :
    ¬ boxB u (t-1) ∨ filled (t-1) := by
  by_cases hit : boxB u (t-1)
  · unfold boxB at hit
    exact Or.inr (prev _ (by omega) (by omega))
  exact Or.inl hit

theorem predict {I : Type} (s : Finset I) (p q g : I → ℝ)
    (bound : ∀ i ∈ s, |g i| ≤ 1) :
    |(∑ i ∈ s, p i * g i) - ∑ i ∈ s, q i * g i| ≤ ∑ i ∈ s, |p i - q i| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (bound i hi)

theorem complementary {I : Type} [DecidableEq I] (s : Finset I) (a b : Bool)
    (diff : a ≠ b) (label : I → Bool) :
    (s.filter fun i ↦ label i ≠ a).card + (s.filter fun i ↦ label i ≠ b).card = s.card := by
  have eq : (s.filter fun i ↦ label i ≠ b) = (s.filter fun i ↦ ¬ (label i ≠ a)) := by
    apply filter_congr
    intro i _
    cases a <;> cases b <;> cases label i <;> simp_all
  rw [eq]
  exact card_filter_add_card_filter_not ..

theorem variance_step {I : Type} (s : Finset I) (p z : I → ℝ) (fine coarse : ℝ)
    (residual : ∑ i ∈ s, p i * (z i - fine) = 0) :
    (∑ i ∈ s, p i * (z i - coarse)^2) =
      (∑ i ∈ s, p i * (z i - fine)^2) + (∑ i ∈ s, p i) * (fine-coarse)^2 := by
  have aux : (∑ i ∈ s, p i * (z i - coarse)^2) =
      (∑ i ∈ s, p i * (z i - fine)^2) + (∑ i ∈ s, p i) * (fine-coarse)^2 +
      (∑ i ∈ s, p i * (z i - fine)) * (2*(fine-coarse)) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [aux, residual, zero_mul, add_zero]

end Proofs.BeeKEM.RowJoint
