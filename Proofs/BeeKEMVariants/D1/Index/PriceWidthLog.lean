module

public import Proofs.BeeKEMVariants.D1.Index.PriceWidthUnary

@[expose] public section

namespace BeeKEMVariants.Dynamic.PriceWidth

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage D1Wire
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

theorem degree {n z c d : ℕ} (limit : n ≤ c*(z+1)^d) :
    Meta.width n ≤ 2*(c.size + Nat.clog 2 (z+1)*d) + 1 := by
  have bit : n.size ≤ c.size + Nat.clog 2 (z+1)*d := by
    apply Nat.size_le.mpr
    rw [Nat.pow_add,Nat.pow_mul]
    apply lt_of_le_of_lt limit
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self c) (by positivity))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) d))
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 bit) _

def Logarithmic (f : ℕ → ℕ) :=
  ∃ K : ℕ, ∀ z, f z ≤ K * Nat.log 2 (z+2)

theorem from_power {f : ℕ → ℕ} (poly : Power f) :
    Logarithmic (fun z ↦ Meta.width (f z)) := by
  obtain ⟨c,d,le⟩ := poly
  refine ⟨2*c.size + 1 + 4*d,fun z ↦ (degree (le z)).trans ?_⟩
  let h := Nat.log 2 (z+2)
  have pos : 0 < h := Nat.log_pos (by decide) (by omega)
  have raw : Nat.clog 2 (z+1) ≤ h+1 :=
    Nat.clog_le_of_le_pow (le_of_lt ((Nat.lt_succ_self (z+1)).trans
      (Nat.lt_pow_succ_log_self (by decide) (z+2))))
  have scaled := Nat.mul_le_mul_left d (show Nat.clog 2 (z+1) ≤ 2*h by omega)
  rw [Nat.mul_left_comm d 2] at scaled
  have offset := Nat.le_mul_of_pos_right (2*c.size+1) pos
  rw [Nat.add_mul,Nat.mul_assoc 4,Nat.mul_comm _ d]
  change _ ≤ (2*c.size+1)*h + 4*(d*h)
  omega

open Filter Asymptotics

def RealLog (f : ℕ → ℕ) :=
  (fun z ↦ (f z : ℝ)) =O[atTop] (fun z : ℕ ↦ Real.log (z+2))

theorem real_log {f : ℕ → ℕ} (small : Logarithmic f) : RealLog f := by
  obtain ⟨K,le⟩ := small
  apply Asymptotics.isBigO_of_le' (c := (K:ℝ) / Real.log 2)
  intro z
  have logpos : 0 < Real.log (z+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) z])
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have compare : (Nat.log 2 (z+2) : ℝ) * Real.log 2 ≤ Real.log (z+2) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.pow_log_le_self 2 (show z+2 ≠ 0 by omega))
  rw [Real.norm_natCast,Real.norm_of_nonneg logpos.le,← mul_div_right_comm,
    le_div_iff₀ log2]
  have bound : (f z : ℝ) ≤ (K : ℝ) * Nat.log 2 (z+2) := by exact_mod_cast le z
  exact (mul_le_mul_of_nonneg_right bound log2.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left compare (Nat.cast_nonneg K))

end BeeKEMVariants.Dynamic.PriceWidth
