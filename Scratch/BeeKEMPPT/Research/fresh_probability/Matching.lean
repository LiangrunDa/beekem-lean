import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.FreshProbability.Matching

noncomputable section

variable {T Q : Type} [DecidableEq Q]

def diff (a b q : Q) : ℝ :=
  (if a = q then (1 : ℝ) else 0) - (if b = q then (1 : ℝ) else 0)

def miss (a b : Q) : ℝ := if a = b then 0 else 1

theorem diff_pos {a b q : Q} (h : 0 < diff a b q) : a = q ∧ b ≠ q := by
  unfold diff at h
  split_ifs at h <;> first | exact ⟨by assumption, by assumption⟩ | linarith

theorem diff_neg {a b q : Q} (h : diff a b q < 0) : a ≠ q ∧ b = q := by
  unfold diff at h
  split_ifs at h <;> first | exact ⟨by assumption, by assumption⟩ | linarith

theorem two_misses [Fintype Q] (a b : Q) :
    ∑ q, |diff a b q| = 2 * miss a b := by
  by_cases hab : a = b
  · simp [hab, diff, miss]
  have h : ∀ q, |diff a b q| =
      (if a = q then (1 : ℝ) else 0) + (if b = q then (1 : ℝ) else 0) := by
    intro q
    by_cases ha : a = q
    · subst q
      simp [diff, Ne.symm hab]
    by_cases hb : b = q
    · subst q
      simp [diff, hab]
    simp [diff, ha, hb]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp [hab, miss]
  ring

variable [Fintype T]

theorem invariant (x y : T → Q) (π : T ≃ T) (q : Q) :
    ∑ t, diff (x t) (y (π t)) q = ∑ t, diff (x t) (y t) q := by
  simp only [diff, Finset.sum_sub_distrib]
  rw [π.sum_comp (fun t ↦ if y t = q then (1 : ℝ) else 0)]

theorem one_direction (x y : T → Q) (π : T ≃ T)
    (best : ∀ ρ : T ≃ T, ∑ t, miss (x t) (y (π t)) ≤ ∑ t, miss (x t) (y (ρ t)))
    (q : Q) :
    (∀ t, 0 ≤ diff (x t) (y (π t)) q) ∨ (∀ t, diff (x t) (y (π t)) q ≤ 0) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  have ne : i ≠ j := by
    intro he
    subst j
    linarith
  obtain ⟨hia, hib⟩ := diff_neg hi
  obtain ⟨hja, hjb⟩ := diff_pos hj
  let ρ := (Equiv.swap i j).trans π
  have swap : ∀ t, miss (x t) (y (ρ t)) + (if t = j then 1 else 0) ≤
      miss (x t) (y (π t)) := by
    intro t
    by_cases ht : t = j
    · subst t
      simp [miss, ρ, hja, hib, Ne.symm hjb]
    by_cases ho : t = i
    · subst t
      simp only [ρ, Equiv.trans_apply, Equiv.swap_apply_left, miss, hib,
        ite_eq_right hia, ite_eq_right ne, add_zero]
      split <;> linarith
    simp [ρ, ht, Equiv.swap_apply_of_ne_of_ne ho ht]
  have k := Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ swap t)
  rw [Finset.sum_add_distrib] at k
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at k
  linarith [best ρ]

theorem minimum [Fintype Q] (x y : T → Q) :
    ∃ π : T ≃ T, 2 * (∑ t, miss (x t) (y (π t))) =
      ∑ q, |∑ t, diff (x t) (y t) q| := by
  classical
  obtain ⟨π, _, best⟩ := Finset.exists_min_image (Finset.univ : Finset (T ≃ T))
    (fun ρ ↦ ∑ t, miss (x t) (y (ρ t))) Finset.univ_nonempty
  refine ⟨π, ?_⟩
  rw [Finset.mul_sum]
  simp_rw [← two_misses]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← invariant x y π q]
  rcases one_direction x y π (fun ρ ↦ best ρ (Finset.mem_univ ρ)) q with h | h
  · simp_rw [abs_of_nonneg (Finset.sum_nonneg fun t _ ↦ h t), abs_of_nonneg (h _)]
  · simp_rw [abs_of_nonpos (Finset.sum_nonpos fun t _ ↦ h t), abs_of_nonpos (h _),
      Finset.sum_neg_distrib]

theorem lower [Fintype Q] (x y : T → Q) (π : T ≃ T) :
    (∑ q, |∑ t, diff (x t) (y t) q|) ≤ 2 * (∑ t, miss (x t) (y (π t))) := by
  rw [Finset.mul_sum]
  simp_rw [← two_misses]
  rw [Finset.sum_comm (s := Finset.univ (α := T)) (t := Finset.univ (α := Q))]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [← invariant x y π q]
  exact Finset.abs_sum_le_sum_abs _ _

end

noncomputable section

variable {T Q : Type}

def align (p : ℕ → ℕ) (π : ℕ → T ≃ T) (v : ℕ) : T ≃ T :=
  if _h : p v < v then (align p π (p v)).trans (π v) else Equiv.refl T
termination_by v

theorem forest [Fintype T] [Fintype Q] [DecidableEq Q] (p : ℕ → ℕ)
    (x y : ℕ → T → Q) :
    ∃ ρ : ℕ → T ≃ T, ∀ v, p v < v →
      2 * (∑ t, miss (x v (ρ (p v) t)) (y v (ρ v t))) =
        ∑ q, |∑ t, diff (x v t) (y v t) q| := by
  choose π hπ using fun v ↦ minimum (x v) (y v)
  refine ⟨align p π, ?_⟩
  intro v hv
  rw [← hπ v, align.eq_def p π v, dite_eq_left hv]
  exact congrArg (fun r : ℝ ↦ 2 * r)
    ((align p π (p v)).sum_comp (fun t ↦ miss (x v t) (y v (π v t))))

end

end BeeKEM.Research.FreshProbability.Matching

#print axioms BeeKEM.Research.FreshProbability.Matching.minimum
#print axioms BeeKEM.Research.FreshProbability.Matching.forest
