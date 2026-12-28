import Scratch.BeeKEMPPT.Research.matrix.SignedComposition

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor
open Finset
open scoped Classical

variable {K V : Type*} [Fintype K] [Fintype V]
    (μ Q σ P : V → ℝ) (r : V → K → ℝ) (δ : ℝ) (A : K → V) (G : V → Bool)

def Reproduces (f : V → ℝ) : Prop :=
  ∀ v, (∑ i, r v i * f (A i)) = if G v then f v else 0

def probeCost (v : V) := P v + charge δ A v

def missing := ∑ v, if G v then 0 else μ v

omit [Fintype V] in
theorem linear {Z : Type*} [Fintype Z] {φ : V → Z → ℝ}
    (repr : ∀ z, Reproduces r A G (fun v ↦ φ v z)) {f : V → ℝ}
    (comb : ∃ p : Z → ℝ, ∀ v, f v = ∑ z, p z * φ v z) :
    Reproduces r A G f := by
  obtain ⟨p,h⟩ := comb
  intro v
  simp only [h, mul_sum, mul_left_comm (r v _) (p _)]
  rw [sum_comm]
  simp_rw [← mul_sum, fun z ↦ repr z v]
  split <;> simp

theorem charge_integral (f : V → ℝ) :
    (∑ v, charge δ A v * f v) = ∑ i, δ * f (A i) := by
  simp only [charge, sum_mul]
  rw [sum_comm]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

omit [Fintype K] in

theorem probe_identity {l : ℕ} (B : Fin l → V) (i : K) :
    coeff (charge (l:ℝ)⁻¹ B) r i = (l:ℝ)⁻¹ * ∑ b, r (B b) i := by
  rw [coeff, mul_sum]
  refine Eq.trans ?_ (charge_integral (l:ℝ)⁻¹ B (fun v ↦ r v i))
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem expand (f : V → ℝ) (repr : Reproduces r A G f) :
    (∑ v, (if G v then μ v else 0) * f v) = ∑ i, coeff μ r i * f (A i) := by
  simp only [coeff, sum_mul]
  rw [sum_comm (s := (univ : Finset K))]
  refine sum_congr rfl fun v _ ↦ ?_
  calc
    _ = μ v * (∑ i, r v i * f (A i)) := by rw [repr v]; split <;> simp
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

omit [Fintype K] in
theorem coefficient (diff : ∀ v, μ v = Q v + σ v)
    (small : Good σ r (δ/3))
    (probe : ∀ i, coeff Q r i ≤ coeff P r i + δ/3) (i : K) :
    coeff μ r i + δ/3 ≤ coeff P r i + δ := by
  have eq : coeff μ r i = coeff Q r i + coeff σ r i := by
    simp only [coeff, diff, mul_add, sum_add_distrib]
  linarith [probe i, (abs_le.mp (small i)).2]

theorem restricted (hs : ∀ v, |σ v| ≤ μ v) (small : Good σ r (δ/3)) (v : V) :
    |localWeight σ r (δ/3) A G v| ≤ (if G v then μ v else 0) + charge (δ/3) A v := by
  rw [localWeight, ite_eq_left small]
  refine (abs_sub _ _).trans (add_le_add ?_ (correction_le σ r (δ/3) A small v))
  split
  · exact hs _
  · exact abs_zero.le

theorem empirical (hs : ∀ v, |σ v| ≤ μ v) (diff : ∀ v, μ v = Q v + σ v)
    (hp : ∀ v, 0 ≤ P v) (small : Good σ r (δ/3))
    (probe : ∀ i, coeff Q r i ≤ coeff P r i + δ/3)
    (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (repr : Reproduces r A G f) :
    (∑ v, |localWeight σ r (δ/3) A G v| * f v) ≤ ∑ v, probeCost P δ A v * f v := by
  refine (sum_le_sum (s := univ) fun v _ ↦
    mul_le_mul_of_nonneg_right (restricted μ σ r δ A G hs small v) (hf v)).trans ?_
  simp only [probeCost, add_mul, sum_add_distrib]
  rw [expand μ r A G f repr, charge_integral (δ/3), charge_integral δ]
  have bound : (∑ i, coeff P r i * f (A i)) ≤ ∑ v, P v * f v := by
    rw [← expand P r A G f repr]
    refine sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (hf v)
    split
    · exact le_rfl
    · exact hp v
  refine le_trans ?_ (add_le_add bound le_rfl)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (coefficient μ Q σ P r δ diff small probe i) (hf _)

theorem empirical_error (hs : ∀ v, |σ v| ≤ μ v) (hδ : 0 ≤ δ)
    (small : Good σ r (δ/3)) :
    (∑ v, |localWeight σ r (δ/3) A G v - σ v|) ≤
      missing μ G + (Fintype.card K:ℝ)*(δ/3) := by
  refine (sum_le_sum (s := univ) fun v _ ↦ local_error σ r (δ/3) A G hs (by positivity) v).trans ?_
  simp only [ite_eq_left small, add_zero, sum_add_distrib, charge_mass, missing, le_refl]

end Proofs.BeeKEM.Security.SignedAnchor
