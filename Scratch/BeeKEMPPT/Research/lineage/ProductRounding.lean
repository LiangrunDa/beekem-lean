import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp

namespace Proofs.BeeKEM.Security.ProductRounding

open Finset Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The ambiguity at a split is paid only on the parent's invisible directions. -/
theorem split [FiniteDimensional K V] (L A B : Submodule K V) (S T : V →ₗ[K] W)
    (h₀ : ∀ v ∈ A, v ∈ L ∧ S v = 0)
    (h₁ : ∀ v ∈ B, v ∈ L ∧ S v = T v) :
    finrank K A + finrank K B ≤
      finrank K L + finrank K (L ⊓ LinearMap.ker T : Submodule K V) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  apply Nat.add_le_add
  · exact Submodule.finrank_mono
      (sup_le (fun _ h => (h₀ _ h).1) (fun _ h => (h₁ _ h).1))
  · apply Submodule.finrank_mono
    intro v hv
    exact ⟨(h₀ v hv.1).1, (h₁ v hv.2).2.symm.trans (h₀ v hv.1).2⟩

/-- Exact probability times the accumulated cost and the initial dimension. -/
theorem path (n : ℕ) (d a : ℕ → K) (hd : ∀ i, d i ≠ 0) (ha : ∀ i, a i ≠ 0) :
    (∏ i ∈ range n, d (i + 1) / a i) * d 0 * (∏ i ∈ range n, a i / d i) = d n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ]
    calc
      _ = ((∏ i ∈ range n, d (i+1) / a i) * d 0 * (∏ i ∈ range n, a i / d i)) *
          (d (n+1) / a n * (a n / d n)) := by ac_rfl
      _ = d (n+1) := by rw [ih]; field_simp [ha n, hd n]

/-- Every vanishing column relation, projected to any one monomial, belongs to C. -/
theorem product_budget {I : Type*} [Fintype I] [FiniteDimensional K V]
    (F : (I → V) →ₗ[K] W) (C : Subspace K V)
    (h : ∀ v ∈ LinearMap.ker F, ∀ i, v i ∈ C) :
    Fintype.card I * finrank K C.dualAnnihilator ≤ finrank K F.range := by
  let f : LinearMap.ker F →ₗ[K] (I → C) :=
    { toFun := fun v i => ⟨v.val i, h v.val v.property i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hxy i))
  have hk := LinearMap.finrank_le_finrank_of_injective hf
  have hr := F.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype, sum_const, card_univ, smul_eq_mul] at hk hr
  rw [← C.finrank_add_finrank_dualAnnihilator_eq, Nat.mul_add] at hr
  omega

/-- The disjoint coordinate embeddings allow all child dimensions to be paid at once. -/
theorem child_budget {I A : Type*} [Fintype I] [Fintype A] [FiniteDimensional K V]
    (F : (I → V) →ₗ[K] W) (C : Subspace K V)
    (h : ∀ v ∈ LinearMap.ker F, ∀ i, v i ∈ C)
    {U : A → Type*} [∀ a, AddCommGroup (U a)] [∀ a, Module K (U a)]
    [∀ a, FiniteDimensional K (U a)]
    (J : (∀ a, U a) →ₗ[K] C.dualAnnihilator) (hJ : Function.Injective J) :
    Fintype.card I * (∑ a, finrank K (U a)) ≤ finrank K F.range := by
  have hdim := LinearMap.finrank_le_finrank_of_injective hJ
  rw [finrank_pi_fintype] at hdim
  exact (Nat.mul_le_mul_left _ hdim).trans (product_budget F C h)

end Proofs.BeeKEM.Security.ProductRounding
