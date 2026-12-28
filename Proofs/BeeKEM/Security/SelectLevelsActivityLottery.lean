module

public import Proofs.BeeKEM.Security.SelectLevelsActivityExclude

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Fractional

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X Y : Type} {s B : Nat} {P₀ : X → Prop} {rel : Y → X → Prop}

structure Lottery (Y : Type) where
  size : Nat
  pick : Fin size → Y
  weight : Fin size → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  total : ∑ j, weight j ≤ 1

namespace Lottery

variable (L : Lottery Y)

noncomputable def hit (p : Y → Prop) : ℝ := by
  classical
  exact ∑ j, if p (L.pick j) then L.weight j else 0

theorem mono {p r : Y → Prop} (le : ∀ y, p y → r y) : L.hit p ≤ L.hit r := by
  classical
  apply sum_le_sum
  intro j _
  by_cases yes : p (L.pick j)
  · simp [yes,le _ yes]
  simp only [yes,ite_false]
  split
  · exact L.nonneg j
  exact le_rfl

theorem average (rel : Y → X → Prop) [∀ y, DecidablePred (rel y)] (J : Finset X) :
    (∑ x ∈ J, L.hit (fun y ↦ rel y x)) =
      ∑ j, ((J.filter (rel (L.pick j))).card : ℝ) * L.weight j := by
  classical
  unfold hit
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  calc
    _ = ∑ _x ∈ J.filter (rel (L.pick j)), L.weight j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases h : rel (L.pick j) x <;> simp [h]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem batch (pos : 0 < s) (budget : 0 < B)
    (many : ∀ x, P₀ x → 1 ≤ (B : ℝ) * L.hit (fun y ↦ rel y x)) :
    PartialCover.Batch P₀ rel B s := by
  classical
  intro J needed card
  have lower : (J.card : ℝ) ≤ (B : ℝ) * ∑ x ∈ J, L.hit (fun y ↦ rel y x) := by
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := J) fun x mem ↦ many x (needed x mem))
  by_contra none
  have less (j : Fin L.size) : (J.filter (rel (L.pick j))).card ≤ s - 1 := by
    have lt : (J.filter (rel (L.pick j))).card < s :=
      lt_of_not_ge fun ge ↦ none ⟨L.pick j,_,filter_subset _ _,ge,
        fun _ mem ↦ (mem_filter.mp mem).2⟩
    omega
  have upper : (∑ x ∈ J, L.hit (fun y ↦ rel y x)) ≤ ((s-1 : Nat) : ℝ) := by
    rw [average]
    refine le_trans (b := ∑ j, ((s-1 : Nat) : ℝ) * L.weight j)
      (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (less j)) (L.nonneg j)) ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) L.total
  have le : J.card ≤ B * (s-1) := by
    exact_mod_cast lower.trans (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _))
  rw [card] at le
  exact (Nat.mul_lt_mul_of_pos_left (by omega : s-1 < s) budget).not_ge le

end Lottery

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Fractional
