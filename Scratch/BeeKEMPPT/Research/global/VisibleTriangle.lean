import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace BeeKEM.VisibleTriangle

open Finset

variable (W : Nat → Nat → ℝ) (A L : Nat)

noncomputable def challenge (i d : Nat) := W i d - W (i+1) d
noncomputable def wallet (d i : Nat) := W i d - W i (d+1)

private theorem path (x y : Nat → ℝ)
    (eq : ∀ i, x i + y i = W i (A+i) - W (i+1) (A+(i+1))) :
    W 0 0 - W L 0 =
      (∑ i ∈ range L, x i) +
      (∑ d ∈ range A, (wallet W d 0 - wallet W d L)) +
      (∑ i ∈ range L, (y i - wallet W (A+i) L)) := by
  have cross : (∑ i ∈ range L, x i) + (∑ i ∈ range L, y i) =
      W 0 A - W L (A+L) := by
    rw [← sum_add_distrib]
    simp_rw [eq]
    exact sum_range_sub' (fun i ↦ W i (A+i)) L
  have late : (∑ i ∈ range L, wallet W (A+i) L) = W L A - W L (A+L) :=
    sum_range_sub' (fun i ↦ W L (A+i)) L
  have old (t : Nat) : (∑ d ∈ range A, wallet W d t) = W t 0 - W t A :=
    sum_range_sub' (W t) A
  rw [sum_sub_distrib, sum_sub_distrib, late, old, old]
  linarith

theorem after_publication :
    W 0 0 - W L 0 =
      (∑ i ∈ range L, challenge W i (A+i+1)) +
      (∑ d ∈ range A, (wallet W d 0 - wallet W d L)) +
      (∑ i ∈ range L, (wallet W (A+i) i - wallet W (A+i) L)) := by
  apply path
  intro i
  unfold challenge wallet
  rw [← Nat.add_assoc]
  linarith

theorem before_publication :
    W 0 0 - W L 0 =
      (∑ i ∈ range L, challenge W i (A+i)) +
      (∑ d ∈ range A, (wallet W d 0 - wallet W d L)) +
      (∑ i ∈ range L, (wallet W (A+i) (i+1) - wallet W (A+i) L)) := by
  apply path
  intro i
  unfold challenge wallet
  rw [← Nat.add_assoc]
  linarith

#print axioms after_publication
#print axioms before_publication

end BeeKEM.VisibleTriangle
