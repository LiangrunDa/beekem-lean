module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Proofs.BeeKEM.Security.SelectLevelsFoldSeparate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Cuts

open Finset
open TracePlan (chosen required mem_chosen roster Ordered InitialClear ExtraClear)
open LeafChoice (blocked)
open Exposure (fee revealed)
open Common.Pack (Labeling)
open Neighborhood (Coord value)

variable {k L R r : Nat} {A : Finset (User m)} {J : Finset (Slot q)}

namespace Size

variable {n w b : Nat}

theorem lower (cap : b*w ≤ n) : b^w ≤ n.choose w := by
  induction w generalizing n with
  | zero => simp
  | succ w ih =>
    by_cases zero : b = 0
    · simp [zero]
    cases n with
    | zero => simp [zero] at cap
    | succ n =>
      have prev : b*w ≤ n := by rw [Nat.mul_succ] at cap; omega
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos w)
      rw [← Nat.add_one_mul_choose_eq,pow_succ',mul_comm _ (w+1),← mul_assoc,
        mul_comm (w+1)]
      exact Nat.mul_le_mul cap (ih prev)

theorem factorial (w : Nat) : (w : ℝ)^w / w.factorial ≤ 3^w := by
  calc
    _ ≤ Real.exp w := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg w) w
    _ = Real.exp 1 ^ w := by rw [← Real.exp_natCast_mul,mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le w

theorem upper (cap : n ≤ b*w) : n.choose w ≤ (b*3)^w := by
  suffices (n.choose w : ℝ) ≤ ((b : ℝ)*3)^w by exact_mod_cast this
  calc
    _ ≤ (n : ℝ)^w / w.factorial := Nat.choose_le_pow_div w n
    _ ≤ ((b : ℝ)*w)^w / w.factorial := by
      gcongr
      exact_mod_cast cap
    _ = (b : ℝ)^w * ((w : ℝ)^w / w.factorial) := by rw [mul_pow,mul_div_assoc]
    _ ≤ (b : ℝ)^w * 3^w := mul_le_mul_of_nonneg_left (factorial w) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

def units (n w : Nat) := Nat.log 2 (n/w) * w

theorem bits (half : 2*w ≤ n) :
    2^units n w ≤ n.choose w ∧ n.choose w ≤ 2^(4*units n w) := by
  by_cases zero : w = 0
  · simp [zero,units]
  have pos : 0 < w := Nat.pos_of_ne_zero zero
  have many : 2 ≤ n/w := (Nat.le_div_iff_mul_le pos).mpr half
  let d := Nat.log 2 (n/w)
  have lo : 2^d ≤ n/w := Nat.pow_log_le_self _ (by omega)
  have hi : n/w < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have one : 0 < d := Nat.log_pos (by decide) many
  constructor
  · rw [units,pow_mul]
    exact lower ((Nat.le_div_iff_mul_le pos).mp lo)
  calc
    n.choose w ≤ (2^(d+1)*3)^w := upper ((Nat.div_lt_iff_lt_mul pos).mp hi).le
    _ ≤ (2^(d+1)*2^2)^w := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by decide)) _
    _ = 2^((d+1+2)*w) := by rw [← pow_add,← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      change (d+1+2)*w ≤ 4*(d*w)
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega))

def weight (a b : Nat) := units (a+b) (min a b)

theorem weigh (a b : Nat) :
    2^weight a b ≤ (a+b).choose a ∧ (a+b).choose a ≤ 2^(4*weight a b) := by
  have eq : (a+b).choose a = (a+b).choose (min a b) := by
    rcases le_total a b with le|le
    · rw [min_eq_left le]
    rw [min_eq_right le,Nat.choose_symm_add]
  rw [eq]
  exact bits (by omega)

end Size

end Cuts

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
