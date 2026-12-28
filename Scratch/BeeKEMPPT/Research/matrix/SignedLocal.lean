import Scratch.BeeKEMPPT.Research.matrix.SignedTensor
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor.Product
open Finset

variable {I : Type*} {V : I → Type*}

abbrev Others (V : I → Type*) (i : I) := ∀ j : {j // j ≠ i}, V j

abbrev Components (V : I → Type*) := ∀ i, Others V i → V i → ℝ

def rest (i : I) (x : ∀ j, V j) : Others V i := fun j ↦ x j

def span [Fintype I] (g : Components V) (x : ∀ j, V j) := ∑ i, g i (rest i x) (x i)

def Kills [∀ i, Fintype (V i)] (τ : Weights V) (g : Components V) : Prop :=
  ∀ i y, ∑ v, τ i v * g i y v = 0

theorem kills_dot [∀ i, Fintype (V i)] {Z : I → Type*} [∀ i, Fintype (Z i)]
    (τ : Weights V) (φ : ∀ i, V i → Z i → ℝ)
    (p : ∀ i, Others V i → Z i → ℝ) (h : ∀ i z, ∑ v, τ i v * φ i v z = 0) :
    Kills τ (fun i y v ↦ ∑ z, p i y z * φ i v z) := by
  intro i y
  simp only [mul_sum, mul_left_comm (τ i _) (p i y _)]
  rw [sum_comm]
  simp_rw [← mul_sum, h, mul_zero, sum_const_zero]

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]

omit [∀ i, Fintype (V i)] in
private theorem factor (τ : Weights V) (i : I) (x : ∀ j, V j) :
    tensor τ x = (∏ j : {j // j ≠ i}, τ j (x j)) * τ i (x i) := by
  rw [tensor, ← prod_erase_mul _ _ (mem_univ i)]
  rw [prod_subtype (p := fun j ↦ j ≠ i) _ (by intro; simp)]

theorem killed (τ : Weights V) (g : Components V) (h : Kills τ g) :
    integral τ (span g) = 0 := by
  simp only [integral, span, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ ↦ ?_
  let E := (Equiv.piSplitAt i V).trans (Equiv.prodComm _ _)
  let q : Others V i → ℝ := fun y ↦ ∏ j : {j // j ≠ i}, τ j (y j)
  refine (Fintype.sum_equiv E _
      (fun z ↦ q z.1 * (τ i z.2 * g i z.1 z.2)) (fun x ↦ ?_)).trans ?_
  · rw [factor τ i x, mul_assoc]
    rfl
  · rw [← univ_product_univ, sum_product]
    simp only [← mul_sum, show ∀ y, ∑ v, τ i v * g i y v = 0 from h i, mul_zero, sum_const_zero]

omit [Fintype I] [DecidableEq I] in

theorem Kills.scale {τ : Weights V} {g : Components V} (h : Kills τ g) (a : I → ℝ) :
    Kills (fun i v ↦ a i * τ i v) g := by
  intro i y
  simp only [mul_assoc, ← mul_sum, h i y, mul_zero]

end Proofs.BeeKEM.Security.SignedAnchor.Product
