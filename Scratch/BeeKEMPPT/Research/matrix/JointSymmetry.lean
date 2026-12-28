import Scratch.BeeKEMPPT.Research.matrix.JointRisk
import Scratch.BeeKEMPPT.Research.fresh_probability.Signs

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint
open Finset Real
open scoped BigOperators
open _root_.BeeKEM.Research.FreshProbability (signed selected)

namespace Symmetry
abbrev Double (W : Type) (k : ℕ) := (Fin k → W) × (Fin k → W)
variable {W I : Type} {k : ℕ}

def flip (s : Fin k → Bool) (x : Double W k) : Double W k :=
  (fun j ↦ if s j then x.1 j else x.2 j, fun j ↦ if s j then x.2 j else x.1 j)

theorem twice (s : Fin k → Bool) : Function.Involutive (flip (W := W) s) := by
  intro x
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
    cases e : s j <;> simp [flip,e]

variable (v : I → W → ℝ) (pick : (Fin k → W) → I)

def step (x : Double W k) (i : I) (j : Fin k) := (v i (x.2 j) - v i (x.1 j))/4

theorem step_le (good : ∀ i w, v i w ∈ Set.Icc (-1) 3)
    (x : Double W k) (i : I) (j : Fin k) : step v x i j ^ 2 ≤ 1 := by
  have h := good i (x.1 j)
  have g := good i (x.2 j)
  rw [Set.mem_Icc] at h g
  have r : |step v x i j| ≤ 1 := by
    rw [step, abs_le]
    constructor <;> linarith
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) r 2

def difference (x : Double W k) :=
  empirical x.2 (v (pick x.1)) - empirical x.1 (v (pick x.1))

theorem flip_score (x : Double W k) (s : Fin k → Bool) :
    (k:ℝ) * difference v pick (flip s x) =
      4 * signed (step v x (pick (flip s x).1)) s := by
  rw [difference, empirical, empirical, ← expect_sub_distrib]
  have sum (a : Fin k → ℝ) : (k:ℝ) * (𝔼 i, a i) = ∑ i, a i := by
    simpa only [Fintype.card_fin] using Fintype.card_mul_expect a
  rw [sum, signed, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  generalize pick (flip s x).1 = i
  cases e : s j <;> simp [step,flip,e] <;> ring

variable [Fintype I] [Nonempty I]

theorem flip_upper (good : ∀ i w, v i w ∈ Set.Icc (-1) 3) (x : Double W k) (a : ℝ) :
    a * k * (𝔼 s, difference v pick (flip s x)) ≤
      4 * (log (Fintype.card I) + k*(a^2/2)) := by
  let chosen := fun s ↦ pick (flip s x).1
  have base := selected a (step v x) (step_le v good x) chosen
  rw [Fintype.card_fin] at base
  have h : a * (𝔼 s, signed (step v x (chosen s)) s) ≤ log (Fintype.card I) + k*(a^2/2) := by
    rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
    exact (div_le_iff₀' (by positivity)).mpr base
  rw [mul_assoc, mul_expect]
  simp_rw [flip_score, ← mul_expect]
  unfold chosen at h
  linarith

variable [Fintype W] [Nonempty W] [NeZero k]

omit [Fintype I] [Nonempty I] in
theorem symmetrize :
    (𝔼 z, ((𝔼 w, v (pick z) w) - empirical z (v (pick z)))) =
      𝔼 x, 𝔼 s, difference v pick (flip s x) := by
  have inv (s : Fin k → Bool) :
      (𝔼 x, difference v pick (flip s x)) = 𝔼 x, difference v pick x :=
    Fintype.expect_equiv (⟨flip s,flip s,twice s,twice s⟩ : Equiv.Perm (Double W k)) _ _ (fun _ ↦ rfl)
  rw [expect_comm (f := fun x s ↦ difference v pick (flip s x))]
  simp only [inv, Fintype.expect_const]
  rw [← univ_product_univ, expect_product]
  refine expect_congr rfl fun z _ ↦ ?_
  simp only [difference, expect_sub_distrib, unbiased, Fintype.expect_const]

theorem uniform_bound (good : ∀ i w, v i w ∈ Set.Icc (-1) 3) (a : ℝ) :
    a * k * (𝔼 z, ((𝔼 w, v (pick z) w) - empirical z (v (pick z)))) ≤
      4 * (log (Fintype.card I) + k*(a^2/2)) := by
  rw [symmetrize, mul_expect]
  exact expect_le univ_nonempty fun x _ ↦ flip_upper v pick good x a

end Symmetry
end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint
