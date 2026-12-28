module

public import Proofs.BeeKEMVariants.D1.Wire.PagedReceive

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

def level (x w : ℕ) : Codec.Meter ℕ :=
  if _ : 1 < w then
    let k := (w+1) >>> 1
    let hi := x >>> k
    if hi = 0 then
      let t := level x k
      ⟨t.val,t.ticks+12⟩
    else
      let t := level hi k
      ⟨t.val+k,t.ticks+12⟩
  else ⟨0,3⟩
termination_by w
decreasing_by all_goals simp only [Nat.shiftRight_eq_div_pow,pow_one]; omega

theorem base (x k : ℕ) : Nat.log 2 (x/2^k) = Nat.log 2 x - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.log_div_base,ih,Nat.sub_sub]

def shiftFee (w : ℕ) := 12*Nat.clog 2 w+3

theorem level_ok (x w : ℕ) (fits : x < 2^w) :
    (level x w).val = x.log2 ∧ (level x w).ticks = shiftFee w := by
  induction w using Nat.strong_induction_on generalizing x with
  | ind w ih =>
    rw [level,shiftFee,Nat.log2_eq_log_two]
    by_cases h : 1 < w
    · let k := (w+1)/2
      have lt : k < w := by dsimp only [k]; omega
      have cost : Nat.clog 2 w = Nat.clog 2 k + 1 := by
        rw [Nat.clog_of_one_lt (by decide) h,show w+2-1 = w+1 by omega]
      simp only [dite_eq_left h,Nat.shiftRight_eq_div_pow,pow_one,cost]
      rw [show (w+1)/2 = k from rfl]
      split
      · rename_i zero
        have low := (Nat.div_eq_zero_iff.mp zero).resolve_left (by positivity)
        obtain ⟨val,tick⟩ := ih k lt x low
        simp only [val,tick,Nat.log2_eq_log_two,shiftFee,true_and]
        omega
      rename_i nonzero
      have inside : x / 2^k < 2^k := by
        apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        rw [← pow_add]
        apply fits.trans_le
        apply Nat.pow_le_pow_right (by decide)
        dsimp only [k]
        omega
      have large : k ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide)
        (le_of_not_gt fun h ↦ nonzero (Nat.div_eq_of_lt h))
      obtain ⟨val,tick⟩ := ih k lt _ inside
      simp only [val,tick,Nat.log2_eq_log_two,shiftFee,base]
      omega
    have small : w ≤ 1 := by omega
    have h₂ : x < 2 := fits.trans_le ((Nat.pow_le_pow_right (by decide) small).trans_eq (pow_one _))
    simp [h,Nat.log_of_lt h₂,Nat.clog_of_right_le_one small]

def physicalSlot (w M p o : ℕ) : ℕ :=
  if o = 0 then 0
  else if o = M then 1
  else
    let i := M-o
    if i ≤ p then i+2 else p+3+(level i w).val

theorem physical_eq {w M : ℕ} (fits : M < 2^w) :
    physicalSlot w M = slot M := by
  funext p o
  have h := level_ok (M-o) w ((Nat.sub_le ..).trans_lt fits)
  simp only [physicalSlot,slot,h.1]

theorem bit_width (M : ℕ) : M < 2^Nat.clog 2 (M+1) :=
  Nat.le_pow_clog (by decide) (M+1)

end BeeKEMVariants.Dynamic.D1Wire.Paged
