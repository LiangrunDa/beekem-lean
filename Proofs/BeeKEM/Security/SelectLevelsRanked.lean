module

public import Proofs.BeeKEM.Security.SelectLevelsExpansionCombine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)
open Nearby (Deck edits different before)

noncomputable def weight (a : Nat) : ℝ := 1 / ((a+1:ℝ) * (a+2))

theorem nonneg (a : Nat) : 0 ≤ weight a := by unfold weight; positivity

theorem total (h : Nat) : (∑ a : Fin h, weight a.val) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  have step (a : Nat) :
      weight a = (1:ℝ)/(a+1) - 1/((↑(a+1) : ℝ)+1) := by
    unfold weight
    push_cast
    field_simp
    ring
  simp_rw [step]
  rw [sum_range_sub' (fun a : Nat ↦ (1:ℝ)/(a+1))]
  simp
  positivity

theorem single (a : Nat) : 1 ≤ (6:ℝ) * (↑(max 1 a) : ℝ)^2 * weight a := by
  unfold weight
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  rcases a with _|a
  · norm_num
  rw [max_eq_right (Nat.succ_pos _)]
  push_cast
  nlinarith

variable {α : Type} [Fintype α] (x : α → Fin (h+1))

def charge := ∏ j, max 1 (x j).val

theorem support : 1 ≤ (6:ℝ)^Fintype.card α * (↑(charge x) : ℝ)^2 *
    ∏ j, weight (x j).val := by
  have le := one_le_prod₀ (s := univ) (fun (j : α) _ ↦ single (x j).val)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,prod_pow] at le
  unfold charge
  rw [Nat.cast_prod]
  exact le

def allowed (α : Type) [Fintype α] [DecidableEq α] (h B : Nat) : Finset (α → Fin (h+1)) :=
  univ.filter fun y ↦ charge y ≤ B

theorem size (α : Type) [Fintype α] [DecidableEq α] (h B : Nat) :
    (allowed α h B).card ≤ 6^Fintype.card α * B^2 := by
  classical
  let f := fun y : α → Fin (h+1) ↦ ∏ j, weight (y j).val
  let c := (6:ℝ)^Fintype.card α * (B:ℝ)^2
  have nn (y) : 0 ≤ f y := prod_nonneg fun _ _ ↦ nonneg _
  have tot : (∑ y, f y) ≤ 1 := by
    unfold f
    rw [← Fintype.prod_sum (fun (_ : α) (u : Fin (h+1)) ↦ weight u.val),prod_const]
    exact pow_le_one₀ (sum_nonneg fun _ _ ↦ nonneg _) (total _)
  have le (y) (mem : y ∈ allowed α h B) : 1 ≤ c * f y := by
    have paid := (mem_filter.mp mem).2
    exact (support y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr paid) _) (by positivity)) (nn y))
  have bound : (↑(allowed α h B).card : ℝ) ≤ c := calc
    _ = ∑ _y ∈ allowed α h B, (1:ℝ) := by simp
    _ ≤ ∑ y ∈ allowed α h B, c * f y := sum_le_sum le
    _ = c * ∑ y ∈ allowed α h B, f y := (mul_sum ..).symm
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦ nn y).trans tot)
      (by unfold c; positivity)
    _ = c := mul_one _
  unfold c at bound
  exact_mod_cast bound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked
