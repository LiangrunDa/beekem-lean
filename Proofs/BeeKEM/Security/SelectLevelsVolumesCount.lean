module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (Good)
open TracePlan (required)
open Density (Dense Serves)
open Histograms (Group Shape shape act symmetric orbit representative)
open Cover (touched)

variable {t : Transcript (User m)} {i j : Slot q} {hh : 0 < h}
    {a b r k B R L W : Nat} {c : Seed m q h}

section

variable {X : Type} [Fintype X] [DecidableEq X]

noncomputable def weight (n : Nat) : ℝ := 1 / ((n+1 : ℝ)*(n+2))

theorem weight_eq (n : Nat) :
    weight n = 1 / (n+1 : ℝ) - 1 / ((n+1 : Nat)+1 : ℝ) := by
  unfold weight
  push_cast
  ring_nf
  field_simp
  ring

theorem weight_sum (n : Nat) : ∑ u : Fin n, weight u.val ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  simp only [weight_eq]
  rw [sum_range_sub' (fun i ↦ 1 / (i+1 : ℝ))]
  simp
  positivity

def units (f : X → Fin n) := ∏ x, ((f x).val+1)
noncomputable def mass (f : X → Fin n) := ∏ x, weight (f x).val

omit [DecidableEq X] in
theorem mass_nonneg (f : X → Fin n) : 0 ≤ mass f :=
  prod_nonneg fun _ _ ↦ by unfold weight; positivity

theorem mass_sum (X : Type) [Fintype X] [DecidableEq X] (n : Nat) :
    ∑ f : X → Fin n, mass f ≤ 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : X) (u : Fin n) ↦ weight u.val)]
  have non : 0 ≤ ∑ u : Fin n, weight u.val :=
    sum_nonneg fun _ _ ↦ by unfold weight; positivity
  simpa only [prod_const_one] using prod_le_prod₀ (s := (univ : Finset X))
    (fun _ _ ↦ non) (fun _ _ ↦ weight_sum n)

omit [DecidableEq X] in
theorem mass_lower (f : X → Fin n) :
    1 ≤ ((2^Fintype.card X * (units f)^2 : Nat) : ℝ) * mass f := by
  have high : ∀ u : Fin n, 1 ≤ (2 : ℝ) * (u.val+1)^2 * weight u.val := by
    intro u
    unfold weight
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) u.val]
  simpa only [units,mass,prod_const_one,prod_mul_distrib,prod_const,card_univ,← prod_pow,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
    using prod_le_prod₀ (s := univ) (fun _ _ ↦ zero_le_one) (fun x _ ↦ high (f x))

theorem count (X : Type) [Fintype X] [DecidableEq X] (n W : Nat) :
    Fintype.card {f : X → Fin n // units f ≤ W} ≤ 2^Fintype.card X * W^2 := by
  let S := univ.filter fun f : X → Fin n ↦ units f ≤ W
  let C := 2^Fintype.card X * W^2
  have le : (S.card : ℝ) ≤ (C : ℝ) := by
    calc
      _ = ∑ _f ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ f ∈ S, (C : ℝ) * mass f := by
        refine sum_le_sum fun f mem ↦ (mass_lower f).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (mass_nonneg f))
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_filter.mp mem).2 _)
      _ = (C : ℝ) * ∑ f ∈ S, mass f := (mul_sum ..).symm
      _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _)
        ((sum_le_univ_sum_of_nonneg fun f ↦ mass_nonneg f).trans (mass_sum X n))
  rw [Fintype.card_subtype]
  exact Nat.cast_le (α := ℝ) |>.mp le

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes
