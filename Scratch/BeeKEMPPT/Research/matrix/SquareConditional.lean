import Scratch.BeeKEMPPT.Research.matrix.SquareExchange

noncomputable section
namespace Proofs.BeeKEM.Security.SquarePrediction
open Matrix Finset
open scoped Matrix BigOperators

variable {I S Ω : Type*} [Fintype I] [DecidableEq I] [Fintype S] [Fintype Ω]
    {l : ℝ}

theorem coefficients (M : Matrix I I ℝ) (hl : 0 ≤ l) (i : I) :
    (∑ j ∈ univ.erase i, (project (remove M i) l j i)^2) ≤ 1 := by
  have h := project_firm (remove M i) hl
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)).trans
    ((column_sq h i).trans (diagonal_bounds h i).2)

variable (X : S × Ω → Matrix I I ℝ) (A : S → Finset I)

def retained (l : ℝ) :=
  𝔼 z, 𝔼 i, if i ∈ A z.1 then (T (X z) l i)^2 else 0

def comparison :=
  𝔼 s, 𝔼 w, 𝔼 i ∈ A s, 𝔼 j, (X (s,w) i j)^2

theorem retained_le (hl : 0 ≤ l)
    (sym : ∀ s, Exchangeable (fun w ↦ X (s,w)) (A s)) :
    retained X A l ≤ comparison X A := by
  rw [retained, ← univ_product_univ, expect_product]
  exact expect_le_expect fun s _ ↦ fair_energy _ _ (sym s) hl

theorem dimension_nonneg (hl : 0 ≤ l) : 0 ≤ dimension X l :=
  expect_nonneg fun z _ ↦ expect_nonneg fun i _ ↦ (diagonal_bounds (project_firm (X z) hl) i).1

theorem conditional [Nonempty S] [Nonempty Ω] [Nonempty I] (hl : 0 ≤ l)
    (sym : ∀ s, Exchangeable (fun w ↦ X (s,w)) (A s))
    (sign : S × Ω → I → ℝ) (hs : ∀ z i, |sign z i| ≤ 1) (hx : ∀ z i, |X z i i| ≤ 1)
    {e₁ e₂ b : ℝ}
    (first : |𝔼 z, 𝔼 i, sign z i * T (X z) l i| ≤ e₁)
    (moment : second X l - 2*retained X A l ≤ e₂)
    (cost : comparison X A ≤ b) :
    |𝔼 z, 𝔼 i, sign z i * X z i i| ≤ e₁ + Real.sqrt (l * dimension X l) +
      2 * dimension X l + Real.sqrt (dimension X l * (2*b + e₂)) := by
  have h := (retained_le X A hl sym).trans cost
  have h₂ : second X l ≤ 2*b + e₂ := by linarith
  exact (signed_bound X hl sign hs hx).trans
    (add_le_add (add_le_add (add_le_add first le_rfl) le_rfl)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₂ (dimension_nonneg X hl))))

end Proofs.BeeKEM.Security.SquarePrediction
