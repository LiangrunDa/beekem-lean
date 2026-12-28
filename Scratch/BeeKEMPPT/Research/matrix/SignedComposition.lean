import Scratch.BeeKEMPPT.Research.matrix.SignedRepair

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor.Product
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} [∀ i, Fintype (V i)]

def projected {Z : I → Type*} [∀ i, Fintype (Z i)]
    (φ : ∀ i, V i → Z i → ℝ) (p : ∀ i, Others V i → Z i → ℝ) : Components V :=
  fun i y v ↦ ∑ z, p i y z * φ i v z

theorem repaired {K : Type*} [Fintype K] {X Z : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)]
    (μ σ : Weights V) (ν : Weights X) (r : ∀ i, X i → V i → K → ℝ) (δ : ℝ)
    (A : ∀ i, X i → K → V i) (G : ∀ i, X i → V i → Bool)
    (φ : ∀ i, V i → Z i → ℝ) (p : ∀ i, Others V i → Z i → ℝ)
    (F : (∀ i, V i) → ℝ) (hF : ∀ x, |F x| ≤ 1)
    (mass : ∀ i, ∑ v, μ i v = 1) (hs : ∀ i v, |σ i v| ≤ μ i v)
    (hν : ∀ i x, 0 ≤ ν i x) (norm : ∀ i, ∑ x, ν i x = 1) (hδ : 0 ≤ δ)
    (marg : ∀ i, Marginals (μ i) (ν i) (A i))
    (repr : ∀ i x v, G i x v = true → ∀ z, φ i v z = ∑ j, r i x v j * φ i (A i x j) z)
    (zero : ∀ i x v, G i x v = false → ∀ j, r i x v j = 0) :
    |integral σ F| ≤ residual μ F (projected φ p) +
      (∑ i, (badColumn (μ i) (ν i) (G i) + badGroup (ν i) (σ i) (r i) δ)) +
      2 * Fintype.card I * (Fintype.card K * δ) := by
  let τ : Weights V := fun i ↦ tau (ν i) (σ i) (r i) δ (A i) (G i)
  let η := (Fintype.card K:ℝ) * δ
  have hη : 0 ≤ η := mul_nonneg (Nat.cast_nonneg _) hδ
  have h (i : I) := corrected (μ i) (ν i) (σ i) (r i) δ (A i) (G i) (φ i)
    (mass i) (hs i) (hν i) (norm i) hδ (marg i) (repr i) (zero i)
  have kill : Kills τ (projected φ p) := kills_dot τ φ p fun i ↦ (h i).1
  have bound := uniform μ σ τ F (projected φ p) hη mass hs (fun i ↦ (h i).2.1) hF kill
  refine bound.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have loss : (∑ i, distance τ σ i) ≤
      (∑ i, (badColumn (μ i) (ν i) (G i) + badGroup (ν i) (σ i) (r i) δ)) +
      Fintype.card I * η := by
    have hsum := sum_le_sum (s := univ) fun i _ ↦ (h i).2.2
    simpa only [distance, τ, η, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] using hsum
  have hd : 0 ≤ ∑ i, distance τ σ i :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (div_le_self (add_nonneg hd (mul_nonneg (Nat.cast_nonneg _) hη))
    (le_add_of_nonneg_right hη)).trans ?_
  change _ ≤ _ + 2 * Fintype.card I * η
  linarith

end Proofs.BeeKEM.Security.SignedAnchor.Product
