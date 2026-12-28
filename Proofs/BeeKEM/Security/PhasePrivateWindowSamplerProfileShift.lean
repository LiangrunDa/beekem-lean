module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileIff
public import Proofs.BeeKEM.Security.PhasePrivateBinaryLower

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler

namespace Profile

open Lottery.Retry (hits misses failed)
open Finset
open Tally (yes portion margin distance)
open scoped ENNReal

variable {w n d e : Nat}

variable {α : Type} [Fintype α]

namespace Shift

theorem power {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (u : x ≤ 1) (v : y ≤ 1)
    (ha : 0 ≤ a) (le : x-y ≤ a) (n : Nat) : x^n-y^n ≤ n*a := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = x*(x^n-y^n)+y^n*(x-y) := by ring
      _ ≤ 1*(n*a)+1*a := add_le_add
        ((mul_le_mul_of_nonneg_left ih hx).trans (mul_le_mul_of_nonneg_right u (by positivity)))
        ((mul_le_mul_of_nonneg_left le (pow_nonneg hy _)).trans
          (mul_le_mul_of_nonneg_right (pow_le_one₀ hy v) ha))
      _ = _ := by push_cast; ring

theorem change (hw : 0 < w) (n a t : Nat) :
    survival w n (t-a) - survival w n t ≤ (n:ℝ)*(a/w) := by
  rw [survival,survival,← div_pow,← div_pow]
  apply power (by positivity) (by positivity) _ _ (by positivity)
  · rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sub_le_iff_le_add]
    exact_mod_cast (show w-(t-a) ≤ a+(w-t) by omega)
  · rw [div_le_one (by positivity)]
    exact_mod_cast Nat.sub_le _ _
  · rw [div_le_one (by positivity)]
    exact_mod_cast Nat.sub_le _ _

def move (T : α → Nat) (a : Nat) (u : α) := T u - a

theorem mean_change (hw : 0 < w) (n a : Nat) (T : α → Nat) :
    average (survival w n) (move T a) - average (survival w n) T ≤ (n:ℝ)*(a/w) := by
  have bound := Finset.sum_le_sum (s := univ) (fun u _ ↦ change hw n a (T u))
  rw [sum_const,card_univ,nsmul_eq_mul] at bound
  rw [average,average,← sub_div,← Finset.sum_sub_distrib]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with e|h
  · rw [e,Nat.cast_zero,div_zero]
    positivity
  rw [div_le_iff₀ (by positivity),mul_comm _ (Fintype.card α : ℝ)]
  exact bound

omit [Fintype α] in
theorem below_move (T : α → Nat) (a t : Nat) : below (move T a) t = below T (t+a) := by
  funext u
  apply Bool.eq_iff_iff.mpr
  simp only [below,decide_eq_true_eq]
  exact Nat.sub_le_iff_le_add

end Shift

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
