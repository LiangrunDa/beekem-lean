import Scratch.BeeKEMPPT.Research.matrix.JointPayment

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor.Payment
open Finset
open scoped Classical

variable {V Z K S : Type*} [Fintype V] [Fintype Z] [Fintype K] [Fintype S]

def loss (μ α : V → ℝ) (r : V → K → ℝ) (G : V → Bool) (δ : ℝ) :=
  missing μ G + (if Good α r δ then 0 else 1) + (Fintype.card K:ℝ)*δ

theorem one_loss (μ α : V → ℝ) (r : V → K → ℝ) (G : V → Bool) (δ : ℝ)
    (A : K → V) (f : V → ℝ) (hf : ∀ v, |f v| ≤ 1)
    (mass : ∑ v, μ v = 1) (bound : ∀ v, |α v| ≤ μ v) (hd : 0 ≤ δ) :
    |read α f - read (localWeight α r δ A G) f| ≤ loss μ α r G δ := by
  refine (read_error α _ f hf).trans ((sum_le_sum (s := univ) fun v _ ↦
    local_error α r δ A G bound hd v).trans_eq ?_)
  simp only [sum_add_distrib, charge_mass, loss, missing]
  split <;> simp [mass]

theorem average_read (q : S → ℝ) (α : S → V → ℝ) (σ f : V → ℝ)
    (unbiased : ∀ v, ∑ s, q s * α s v = σ v) :
    read q (fun s ↦ read (α s) f) = read σ f := by
  simp only [read, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, unbiased]

theorem average_pair (q : S → ℝ) (positive : ∀ s, 0 ≤ q s) (unit : ∑ s, q s = 1)
    (b d : S → ℝ) (cost : S → S → ℝ)
    (le : ∀ s t, |b s*b t| ≤ cost s t + d s + d t) :
    (read q b)^2 ≤ joint q q cost + 2 * read q d := by
  rw [sq, read_product]
  calc
    _ ≤ joint q q (fun s t ↦ cost s t + d s + d t) :=
      sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (le s t)) (mul_nonneg (positive s) (positive t))
    _ = _ := by
      have row : (∑ s, ∑ t, q s * q t * d s) = read q d := by
        simp only [← sum_mul, ← mul_sum, unit, mul_one, read]
      have col : (∑ s, ∑ t, q s * q t * d t) = read q d := by
        rw [sum_comm]
        simp only [← sum_mul, unit, one_mul, read]
      simp only [joint, mul_add, sum_add_distrib, row, col]
      ring

theorem second_moment (q : S → ℝ) (positive : ∀ s, 0 ≤ q s) (unit : ∑ s, q s = 1)
    (σ f : V → ℝ) (φ : V → Z → ℝ) (B : V → V → ℝ)
    (μ α : S → V → ℝ) (r : S → V → K → ℝ) (G : S → V → Bool) (A : S → K → V)
    (δ : ℝ) (hd : 0 ≤ δ) (hf : ∀ v, |f v| ≤ 1)
    (mass : ∀ s, ∑ v, μ s v = 1) (bound : ∀ s v, |α s v| ≤ μ s v)
    (unbiased : ∀ v, ∑ s, q s * α s v = σ v)
    (repr : ∀ s z, Reproduces (r s) (A s) (G s) (fun v ↦ φ v z))
    (cover : ∀ s t, Covers (probeCost (μ s) δ (A s)) (probeCost (μ t) δ (A t)) f φ B) :
    (read σ f)^2 ≤
      joint q q (fun s t ↦ min 1 (joint (probeCost (μ s) δ (A s)) (probeCost (μ t) δ (A t)) B)) +
      2 * read q (fun s ↦ loss (μ s) (α s) (r s) (G s) δ) := by
  let ρ := fun s ↦ localWeight (α s) (r s) δ (A s) (G s)
  have cancel' (s : S) (z : Z) : read (ρ s) (fun x ↦ φ x z) = 0 :=
    annihilate (α s) (r s) δ (A s) (G s) _ (repr s z)
  have small (s : S) : |read (α s) f| ≤ 1 :=
    (read_abs _ _ hf).trans ((sum_le_sum fun v _ ↦ bound s v).trans_eq (mass s))
  have dom (s : S) (v : V) : |ρ s v| ≤ probeCost (μ s) δ (A s) v :=
    local_dominate (α s) (r s) δ (A s) (G s) (bound s) hd v
  have err' (s : S) := one_loss (μ s) (α s) (r s) (G s) δ (A s) f hf (mass s) (bound s) hd
  rw [← average_read q α σ f unbiased]
  refine average_pair q positive unit _ _ _ fun s t ↦ ?_
  exact scalar (small s) (small t) (err' s) (err' t)
    (pay (ρ s) (ρ t) _ _ f φ B (dom s) (dom t) (cancel' s) (cancel' t) (cover s t))

end Proofs.BeeKEM.Security.SignedAnchor.Payment
