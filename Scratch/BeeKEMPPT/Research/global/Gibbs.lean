import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Proofs.BeeKEM.Security.Gibbs

open Finset
noncomputable section

variable {A B : Type} (p f : A → ℝ) (s : Finset A)

def scan : ℕ → A → ℝ
  | 0, x => f x
  | n+1, x => (∑ y ∈ s, p y * f y) + (1 - ∑ y ∈ s, p y) * scan n x

theorem class_invariant (m : ℕ) :
    (∑ x ∈ s, p x * scan p f s m x) = ∑ x ∈ s, p x * f x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [scan, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul]
    simp_rw [mul_left_comm (p _) (1 - ∑ y ∈ s, p y)]
    rw [← Finset.mul_sum, ih]
    ring

variable [DecidableEq B] (g : A → B)

theorem invariant (m : ℕ) :
    (∑ x ∈ s, p x * scan p f (s.filter (fun y => g y = g x)) m x) =
       ∑ x ∈ s, p x * f x := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem g),
      ← Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem g) (fun x => p x * f x)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← class_invariant p f _ m]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [(Finset.mem_filter.mp hx).2]

private theorem miss (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) (n : ℕ) :
    (↑n+1) * q * (1-q)^n ≤ 1 - (1-q)^(n+1) := by
  have le : 0 ≤ 1-q := sub_nonneg.mpr hi
  induction n with
  | zero => simp
  | succ n ih =>
      have hq : (1-q)^(n+1) ≤ 1 := pow_le_one₀ le (sub_le_self 1 lo)
      have h₁ := mul_le_mul_of_nonneg_left ih le
      have h₂ := mul_le_mul_of_nonneg_left hq lo
      push_cast
      rw [pow_succ, pow_succ, pow_succ]
      rw [pow_succ] at h₁ h₂
      linarith only [h₁, h₂]

theorem failure_bound (nonneg : ∀ x ∈ s, 0 ≤ p x) (mass : ∑ x ∈ s, p x ≤ 1) (m : ℕ) :
    ((m : ℝ)+1) * (∑ x ∈ s, p x * (1 - ∑ y ∈ s with g y = g x, p y)^m) ≤
      ((s.image g).card : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem g), Finset.mul_sum]
  have ones : ((s.image g).card : ℝ) = ∑ _ ∈ s.image g, (1 : ℝ) := by simp
  rw [ones]
  refine Finset.sum_le_sum (fun b _ => ?_)
  let t := s.filter (fun y => g y = b)
  have lo : 0 ≤ ∑ x ∈ t, p x :=
    Finset.sum_nonneg (fun x hx => nonneg x (Finset.mem_filter.mp hx).1)
  have hi : ∑ x ∈ t, p x ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x hx _ => nonneg x hx)).trans mass
  have hm := (miss _ lo hi m).trans (sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hi) _))
  rw [mul_assoc, Finset.sum_mul] at hm
  refine le_trans (le_of_eq ?_) hm
  refine congrArg _ (Finset.sum_congr rfl (fun x hx => ?_))
  rw [(Finset.mem_filter.mp hx).2]

end
end Proofs.BeeKEM.Security.Gibbs
