module

public import Proofs.BeeKEMVariants.D1.Probe.Color
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}

variable {Y F H : Type} [Fintype F] [Fintype H] [Nonempty H] [DecidableEq H]

omit [DecidableEq H] in
theorem some_heavy (w : H → ℕ) : ∃ h, ∑ t, w t ≤ Fintype.card H * w h := by
  obtain ⟨h,_,hh⟩ := exists_max_image (univ : Finset H) w univ_nonempty
  refine ⟨h,(sum_le_sum hh).trans ?_⟩
  simp

def accepted (good : Y → F → Finset H) (h : H) (y : Y) :=
  univ.filter (fun f ↦ h ∈ good y f)

variable [Fintype Y]

omit [Nonempty H] in
theorem double_count (good : Y → F → Finset H) :
    (∑ h, ∑ y, (accepted good h y).card) = ∑ y, ∑ f, (good y f).card := by
  simp_rw [accepted,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [← sum_filter]
  simp

theorem heavy_color {a : ℕ} {good : Y → F → Finset H}
    (large : ∀ y f, Fintype.card H ≤ a * (good y f).card) :
    ∃ h, Fintype.card Y * Fintype.card F ≤ a * ∑ y, (accepted good h y).card := by
  obtain ⟨h,hm⟩ := some_heavy (fun h ↦ ∑ y, (accepted good h y).card)
  rw [double_count] at hm
  refine ⟨h, Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := H))⟩
  calc
    _ = ∑ _ : Y, ∑ _ : F, Fintype.card H := by simp [mul_assoc]
    _ ≤ ∑ y, ∑ f, a * (good y f).card :=
      sum_le_sum fun y _ ↦ sum_le_sum fun f _ ↦ large y f
    _ = a * ∑ y, ∑ f, (good y f).card := by simp_rw [mul_sum]
    _ ≤ a * (Fintype.card H * ∑ y, (accepted good h y).card) := Nat.mul_le_mul_left a hm
    _ = _ := by rw [mul_comm (Fintype.card H),mul_assoc]

theorem dense_inputs [Nonempty F] {a : ℕ} {good : Y → F → Finset H}
    (total : Fintype.card Y * Fintype.card F * Fintype.card H ≤
      a * ∑ y, ∑ f, (good y f).card) :
    ∃ h, ∃ G : Finset Y, Fintype.card Y ≤ 2*a * G.card ∧
      ∀ y ∈ G, Fintype.card F ≤ 2*a * (accepted good h y).card := by
  obtain ⟨h,more⟩ := some_heavy (fun h ↦ ∑ y, (accepted good h y).card)
  rw [double_count] at more
  have hm := total.trans (Nat.mul_le_mul_left a more)
  rw [mul_comm (Fintype.card H) (∑ y, (accepted good h y).card), ← mul_assoc] at hm
  replace hm := Nat.le_of_mul_le_mul_right hm (Fintype.card_pos (α := H))
  let w (y : Y) := (accepted good h y).card
  let u := Fintype.card F
  let G := univ.filter fun y ↦ u ≤ 2*a * w y
  refine ⟨h,G,?_,fun _ hy ↦ (mem_filter.mp hy).2⟩
  have ub (y : Y) : 2*a * w y ≤ u + if u ≤ 2*a*w y then 2*a*u else 0 := by
    by_cases b : u ≤ 2*a*w y
    · rw [ite_eq_left b]
      have c : w y ≤ u := card_le_univ _
      exact (Nat.mul_le_mul_left (2*a) c).trans (Nat.le_add_left _ _)
    rw [ite_eq_right b,add_zero]
    exact Nat.le_of_not_ge b

  have bound : 2 * (a * ∑ y, w y) ≤ Fintype.card Y * u + 2*a*G.card*u := calc
    _ = ∑ y, 2*a * w y := by rw [← mul_assoc, mul_sum]
    _ ≤ ∑ y, (u + if u ≤ 2*a*w y then 2*a*u else 0) := sum_le_sum fun y _ ↦ ub y
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const]
      simp only [card_univ, nsmul_eq_mul,Nat.cast_id,G]
      rw [mul_left_comm,← mul_assoc]
  change Fintype.card Y * u ≤ a * ∑ y, w y at hm
  have pos : 0 < u := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ pos
  omega

theorem heavy_inputs [Nonempty F] {a : ℕ} {good : Y → F → Finset H}
    (large : ∀ y f, Fintype.card H ≤ a * (good y f).card) :
    ∃ h, ∃ G : Finset Y, Fintype.card Y ≤ 2*a * G.card ∧
      ∀ y ∈ G, Fintype.card F ≤ 2*a * (accepted good h y).card := by
  apply dense_inputs
  calc
    _ = ∑ _ : Y, ∑ _ : F, Fintype.card H := by simp [mul_assoc]
    _ ≤ ∑ y, ∑ f, a * (good y f).card :=
      sum_le_sum fun y _ ↦ sum_le_sum fun f _ ↦ large y f
    _ = a * ∑ y, ∑ f, (good y f).card := by simp_rw [mul_sum]

end BeeKEMVariants.Dynamic.Probe
