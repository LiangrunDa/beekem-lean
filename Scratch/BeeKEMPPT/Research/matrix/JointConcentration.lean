import Scratch.BeeKEMPPT.Research.matrix.JointSymmetry
import Scratch.BeeKEMPPT.Research.matrix.JointValidation

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint
open Finset Real
open scoped BigOperators

theorem tune {M k L B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (cap : L ≤ B)
    (estimate : ∀ a : ℝ, a*k*M ≤ 4*(L+k*(a^2/2))) :
    M ≤ Real.sqrt (32*(B+1)/k) := by
  let a := Real.sqrt (2*(B+1)/k)
  have pos : 0 < a := by unfold a; positivity
  have eq : a^2 = 2*(B+1)/k := Real.sq_sqrt (by positivity)
  have norm : k*a^2 = 2*(B+1) := by rw [eq]; field_simp
  have upper : M ≤ 4*a := by
    apply le_of_mul_le_mul_left _ (mul_pos pos hk)
    nlinarith [estimate a]
  refine upper.trans ?_
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 4*a), mul_pow, eq]
  apply Real.sqrt_le_sqrt
  exact le_of_eq (by ring)

variable {W H I : Type} [Fintype W] [Nonempty W] [Fintype I] [Nonempty I]
    (f g : W → H → ℝ) (menu : I → H × ℝ) {k : ℕ} [NeZero k]

theorem penalty_bound (B : ℕ) (cap : log (Fintype.card I) ≤ B) :
    (𝔼 z : Fin k → W, penalty f g menu z) ≤ Real.sqrt (32*((B:ℝ)+1)/k) := by
  have reach (z : Fin k → W) : ∃ i, penalty f g menu z = discrepancy f g z (menu i) := by
    obtain ⟨i,_,h⟩ := exists_mem_eq_sup' univ_nonempty (fun i ↦ discrepancy f g z (menu i))
    exact ⟨i,h⟩
  choose pick hp using reach
  let v := fun i ↦ bounded f g (menu i)
  have range : ∀ i w, v i w ∈ Set.Icc (-1) 3 := by
    intro i w
    have a := clip_bounds (f w (menu i).1 - (menu i).2)
    have b := clip_bounds (g w (menu i).1 + (menu i).2)
    simp only [Set.mem_Icc, v, bounded] at a b ⊢
    constructor <;> linarith
  simp_rw [hp]
  exact tune (Nat.cast_pos.mpr (NeZero.pos k)) (by positivity) cap (Symmetry.uniform_bound v pick range)

theorem log_size (B : ℕ) (cap : Fintype.card I ≤ 2^B) :
    log (Fintype.card I) ≤ B := by
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := Real.log_le_log pos (Nat.cast_le (α := ℝ) |>.mpr cap)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  have bound : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact h.trans (by simpa using mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) B))

namespace Sides
variable {D U V Y : Type} [Fintype Y] [Nonempty Y]
    (R : Sides D U V W H) (data : Y → D) (Γ : D → I → H × ℝ)

theorem complexity_bound (B : ℕ) (cap : Fintype.card I ≤ 2^B) (k : ℕ) [NeZero k] :
    R.complexity data Γ k ≤ Real.sqrt ((↑(32*(B+1) : ℕ) : ℝ)/k) := by
  simp only [complexity,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  refine expect_le univ_nonempty fun y _ ↦ ?_
  exact penalty_bound _ _ _ B (log_size B cap)

end Sides
end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint
