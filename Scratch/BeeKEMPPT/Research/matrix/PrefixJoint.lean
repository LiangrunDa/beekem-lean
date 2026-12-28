import Scratch.BeeKEMPPT.Research.matrix.PrefixVariation
import CslibFrontier.Crypto.Negligible.Basic

noncomputable section
namespace Proofs.BeeKEM.Security.MultiView
open Finset Cslib
open scoped BigOperators NNReal

private theorem mean_square {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  simpa only [mul_one, one_pow, Fintype.expect_one] using
    expect_mul_sq_le_sq_mul_sq univ f (fun _ ↦ (1 : ℝ))

section finite

variable {J : ℕ} {Θ : Fin J → Type} {X Y : ∀ j, Θ j → Type}
    [∀ j, Fintype (Θ j)] [∀ j θ, Fintype (X j θ)] [∀ j θ, Fintype (Y j θ)]
    (r : ∀ j θ, X j θ → ℕ) (s : ∀ j θ, Y j θ → ℕ) (f : ∀ j, Θ j → ℕ → ℝ)

def budget (b : ℕ) := ∑ j, 𝔼 θ, energy (r j θ) (s j θ) b

def absolute := ∑ j, 𝔼 θ, |gap (r j θ) (s j θ) (f j θ)|

def signed := ∑ j, 𝔼 θ, gap (r j θ) (s j θ) (f j θ)

theorem signed_le : |signed r s f| ≤ absolute r s f := by
  unfold signed absolute
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
  apply abs_le.mpr
  constructor
  · rw [← expect_neg_distrib]
    exact expect_le_expect fun _ _ ↦ neg_abs_le _
  · exact expect_le_expect fun _ _ ↦ le_abs_self _

variable [∀ j, Nonempty (Θ j)] [∀ j θ, Nonempty (X j θ)] [∀ j θ, Nonempty (Y j θ)]

theorem absolute_square {b : ℕ} {V : ℝ}
    (hr : ∀ j θ x, r j θ x < 2^b) (hs : ∀ j θ y, s j θ y < 2^b)
    (hf : ∀ j θ, variation b (f j θ) ≤ V) :
    (absolute r s f)^2 ≤ ((J:ℝ) * (V^2 * (b:ℝ))) * budget r s b := by
  unfold absolute
  refine (sum_square _ _).trans ?_
  rw [card_univ, Fintype.card_fin, mul_assoc (↑J : ℝ), budget]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _ : 0 ≤ (J : ℝ))
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [mul_expect]
  refine (mean_square _).trans (expect_le_expect fun θ _ ↦ ?_)
  rw [sq_abs]
  exact gap_square (hr j θ) (hs j θ) (hf j θ)

end finite

section limit

variable {J b V : ℕ → ℕ} {Θ : ∀ z, Fin (J z) → Type} {X Y : ∀ z j, Θ z j → Type}
    [∀ z j, Fintype (Θ z j)] [∀ z j θ, Fintype (X z j θ)] [∀ z j θ, Fintype (Y z j θ)]
    [∀ z j, Nonempty (Θ z j)] [∀ z j θ, Nonempty (X z j θ)] [∀ z j θ, Nonempty (Y z j θ)]
    (r : ∀ z j θ, X z j θ → ℕ) (s : ∀ z j θ, Y z j θ → ℕ)
    (f : ∀ z j, Θ z j → ℕ → ℝ)

theorem negligible_of_absolute (hJ : PolynomiallyBounded J) (hb : PolynomiallyBounded b)
    (hV : PolynomiallyBounded V)
    (hr : ∀ z j θ x, r z j θ x < 2^(b z)) (hs : ∀ z j θ y, s z j θ y < 2^(b z))
    (hf : ∀ z j θ, variation (b z) (f z j θ) ≤ V z)
    (small : Crypto.Negligible (fun z ↦ ‖budget (r z) (s z) (b z)‖₊))
    {a : ℕ → ℝ} (ha : ∀ z, |a z| ≤ absolute (r z) (s z) (f z)) :
    Crypto.Negligible (fun z ↦ ‖a z‖₊) := by
  refine Crypto.negligible_of_le
    (small.polynomiallyBounded_mul (hJ.mul ((hV.pow 2).mul hb))).sqrt fun z ↦ ?_
  apply NNReal.le_sqrt_iff_sq_le.mpr
  rw [← NNReal.coe_le_coe, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_natCast,
    coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [Nat.cast_mul, Nat.cast_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (ha z) 2).trans
    ((absolute_square (r z) (s z) (f z) (hr z) (hs z) (hf z)).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))

theorem joint_negligible (hJ : PolynomiallyBounded J) (hb : PolynomiallyBounded b)
    (hV : PolynomiallyBounded V)
    (hr : ∀ z j θ x, r z j θ x < 2^(b z)) (hs : ∀ z j θ y, s z j θ y < 2^(b z))
    (hf : ∀ z j θ, variation (b z) (f z j θ) ≤ V z)
    (small : Crypto.Negligible (fun z ↦ ‖budget (r z) (s z) (b z)‖₊)) :
    Crypto.Negligible (fun z ↦ ‖signed (r z) (s z) (f z)‖₊) :=
  negligible_of_absolute r s f hJ hb hV hr hs hf small fun _ ↦ signed_le _ _ _

theorem clipped_negligible (hJ : PolynomiallyBounded J) (hb : PolynomiallyBounded b)
    (hr : ∀ z j θ x, r z j θ x < 2^(b z)) (hs : ∀ z j θ y, s z j θ y < 2^(b z))
    (L : ∀ z j, Θ z j → ℝ) (decode : ∀ z j, Θ z j → ℕ → ℝ)
    (mono : ∀ z j θ, Monotone (decode z j θ))
    (small : Crypto.Negligible (fun z ↦ ‖budget (r z) (s z) (b z)‖₊)) :
    Crypto.Negligible (fun z ↦ ‖signed (r z) (s z)
      (fun j θ ↦ clipped (L z j θ) (decode z j θ))‖₊) := by
  refine joint_negligible r s (fun z j θ ↦ clipped (L z j θ) (decode z j θ)) hJ hb
    (V := fun _ ↦ 2) (by fun_prop) hr hs ?_ small
  intro z j θ
  simpa only [Nat.cast_ofNat] using clipped_variation (b z) (L z j θ) (mono z j θ)

end limit
end Proofs.BeeKEM.Security.MultiView
