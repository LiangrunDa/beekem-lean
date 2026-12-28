import Scratch.BeeKEMPPT.Research.matrix.JointDelta

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor.Payment
open Finset

variable {V Z K S : Type*} [Fintype V] [Fintype Z] [Fintype K] [Fintype S]

theorem direct (μ σ f : V → ℝ) (φ : V → Z → ℝ) (B : V → V → ℝ)
    (ν : S → ℝ) (r : S → V → K → ℝ) (G : S → V → Bool) (A : S → K → V)
    (δ : ℝ) (hd : 0 ≤ δ) (hf : ∀ v, |f v| ≤ 1)
    (mass : ∑ v, μ v = 1) (hs : ∀ v, |σ v| ≤ μ v)
    (hν : ∀ s, 0 ≤ ν s) (norm : ∑ s, ν s = 1)
    (marg : Marginals μ ν A) (repr : ∀ s z, Reproduces (r s) (A s) (G s) (fun v ↦ φ v z))
    (cover : Covers μ μ f φ B) :
    (read σ f)^2 ≤ min 1 (joint μ μ B) +
      2 * (badColumn μ ν G + badGroup ν σ r δ + 2 * Fintype.card K * δ) := by
  let η := (Fintype.card K:ℝ)*δ
  have hη : 0 ≤ η := mul_nonneg (Nat.cast_nonneg _) hd
  let t := tau ν σ r δ A G
  let ρ := fun x ↦ (1+η)⁻¹ * t x
  have dom (x : V) : |ρ x| ≤ μ x :=
    Product.normalized_dominate (I := Unit) (V := fun _ ↦ V)
      (fun _ ↦ μ) (fun _ ↦ t) (η := fun _ ↦ η) (fun _ ↦ hη)
      (fun _ ↦ dominate μ ν σ r δ A G hs hν norm hd marg) () x
  have kill (z : Z) : read ρ (fun x ↦ φ x z) = 0 := by
    have h : ∑ x, t x * φ x z = 0 :=
      exact_mean ν σ r δ A G (fun x ↦ φ x z) (fun s ↦ repr s z)
    simp only [read, ρ, mul_assoc, ← mul_sum, h, mul_zero]
  have d : (∑ x, |ρ x - σ x|) ≤ badColumn μ ν G + badGroup ν σ r δ + 2 * Fintype.card K * δ := by
    have d₀ : (∑ x, |ρ x - σ x|) ≤ ((∑ x, |t x - σ x|) + η)/(1+η) :=
      Product.normalized_distance (I := Unit) (V := fun _ ↦ V)
        (fun _ ↦ μ) (fun _ ↦ σ) (fun _ ↦ t) (η := fun _ ↦ η)
        (fun _ ↦ hη) (fun _ ↦ mass) (fun _ ↦ hs) ()
    have old : (∑ x, |t x - σ x|) ≤ badColumn μ ν G + badGroup ν σ r δ + η :=
      error μ ν σ r δ A G mass hs hν norm hd
    refine d₀.trans ((div_le_self (add_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) hη)
      (le_add_of_nonneg_right hη)).trans ?_)
    unfold η at *
    linarith
  have small := (read_abs σ f hf).trans ((sum_le_sum fun x _ ↦ hs x).trans_eq mass)
  have diff := (read_error σ ρ f hf).trans d
  have bound := scalar small small diff diff (pay ρ ρ μ μ f φ B dom dom kill kill cover)
  rw [← sq, abs_of_nonneg (sq_nonneg _)] at bound
  linarith

end Proofs.BeeKEM.Security.SignedAnchor.Payment
