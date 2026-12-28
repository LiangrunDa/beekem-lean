import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace BeeKEM.PrefixBalance

variable {J : Type} [Fintype J] (e u p : J → ℝ)

def admissible (a b c d : J → ℝ) : Prop :=
  ∀ j, 0 ≤ a j ∧ 0 ≤ b j ∧ 0 ≤ c j ∧ 0 ≤ d j ∧
    a j + b j = e j ∧ c j + d j = u j ∧ (a j + c j) - (b j + d j) = p j

def scores : Set ℝ :=
  {x | ∃ a b c d, admissible e u p a b c d ∧ x = ∑ j, (a j - b j)}

theorem sharp (he : ∀ j, 0 ≤ e j) (hu : ∀ j, 0 ≤ u j)
    (hp : ∀ j, |p j| ≤ e j + u j) :
    IsGreatest (scores e u p) (∑ j, min (e j) (u j + p j)) := by
  let t := fun j ↦ min (e j) (u j + p j)
  constructor
  · refine ⟨fun j ↦ (e j + t j)/2, fun j ↦ (e j - t j)/2,
      fun j ↦ (u j + p j - t j)/2, fun j ↦ (u j - p j + t j)/2, ?_, ?_⟩
    · intro j
      have h₀ := he j
      have h₁ := hu j
      obtain ⟨hl, hr⟩ := abs_le.mp (hp j)
      have t₁ : -e j ≤ t j := le_min (by linarith) (by linarith)
      have t₂ : p j - u j ≤ t j := le_min (by linarith) (by linarith)
      have t₃ : t j ≤ e j := min_le_left _ _
      have t₄ : t j ≤ u j + p j := min_le_right _ _
      exact ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith⟩
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change t j = _
      linarith
  · rintro x ⟨a,b,c,d,ok,rfl⟩
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨_,hb,hc,_,he',hu',hp'⟩ := ok j
    exact le_min (by linarith) (by linarith)

theorem balanced (he : ∀ j, 0 ≤ e j) (hu : ∀ j, 0 ≤ u j) :
    IsGreatest (abs '' scores e u (fun _ ↦ 0)) (∑ j, min (e j) (u j)) := by
  have best : IsGreatest (scores e u (fun _ ↦ 0)) (∑ j, min (e j) (u j)) := by
    simpa only [add_zero] using sharp e u (fun _ ↦ 0) he hu (fun j ↦ by
      rw [abs_zero]
      exact add_nonneg (he j) (hu j))
  constructor
  · exact ⟨_, best.1, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ le_min (he j) (hu j))⟩
  · rintro x ⟨y,hy,rfl⟩
    refine abs_le.mpr ⟨neg_le.mp (best.2 ?_), best.2 hy⟩
    obtain ⟨a,b,c,d,ok,rfl⟩ := hy
    refine ⟨b,a,d,c,?_,?_⟩
    · intro j
      obtain ⟨ha,hb,hc,hd,r,s,t⟩ := ok j
      exact ⟨hb,ha,hd,hc,by linarith,by linarith,by linarith⟩
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ neg_sub _ _

end BeeKEM.PrefixBalance
