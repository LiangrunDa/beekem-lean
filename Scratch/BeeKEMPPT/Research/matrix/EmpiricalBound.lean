import Scratch.BeeKEMPPT.Research.matrix.EmpiricalSwap
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor.Product
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} [∀ i, Fintype (V i)]
    {H : Type*}

def value (Λ : Weights V) (W : H → (∀ i, V i) → ℝ) :=
  min 1 (sInf (Set.range fun h ↦ integral Λ (W h)))

theorem charge_bound [Nonempty H] (σ ρ Λ : Weights V)
    (F : (∀ i, V i) → ℝ) (g : H → Components V) (W : H → (∀ i, V i) → ℝ)
    (hs : ∀ i, ∑ v, |σ i v| ≤ 1) (hr : ∀ i, ∑ v, |ρ i v| ≤ 1)
    (hΛ : ∀ i v, 0 ≤ Λ i v) (hF : ∀ x, |F x| ≤ 1)
    (kill : ∀ h, Kills ρ (g h)) (cover : ∀ h x, |F x - span (g h) x| ≤ W h x)
    (pay : ∀ h i y, (∑ v, |ρ i v| * slice (W h) i y v) ≤ ∑ v, Λ i v * slice (W h) i y v) :
    |integral σ F| ≤ value Λ W + ∑ i, distance ρ σ i := by
  have upper : |integral ρ F| ≤ sInf (Set.range fun h ↦ integral Λ (W h)) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨h,rfl⟩
    refine le_trans ?_ (dominate_slices (fun i v ↦ |ρ i v|) Λ (W h)
      (fun _ _ ↦ abs_nonneg _) hΛ (pay h))
    rw [← sub_zero (integral ρ F), ← killed ρ (g h) (kill h), integral, integral, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
    rw [← mul_sub, abs_mul, tensor, abs_prod]
    exact mul_le_mul_of_nonneg_left (cover h x) (prod_nonneg fun _ _ ↦ abs_nonneg _)
  rw [value, ← min_add_add_right]
  refine le_min ((abs_integral σ F hs hF).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _))) ?_
  calc
    _ = |integral ρ F - (integral ρ F - integral σ F)| := by rw [sub_sub_cancel]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add upper (contract σ ρ F hs hr hF))

variable {K : Type*} [Fintype K]
    (μ Q σ P : Weights V) (r : ∀ i, V i → K → ℝ) (δ : ℝ)
    (A : ∀ i, K → V i) (G : ∀ i, V i → Bool)

def observed : Weights V := fun i ↦ probeCost (P i) δ (A i)

def active : Weights V := fun i ↦ localWeight (σ i) (r i) (δ/3) (A i) (G i)

omit [Fintype I] [DecidableEq I] in
theorem active_mass (mass : ∀ i, ∑ v, μ i v = 1) (hs : ∀ i v, |σ i v| ≤ μ i v)
    (hδ : 0 ≤ δ) (i : I) :
    ∑ v, |active σ r δ A G i v| ≤ 1 + (Fintype.card K:ℝ)*(δ/3) := by
  refine (sum_le_sum (s := univ) fun v _ ↦
    local_dominate (σ i) (r i) (δ/3) (A i) (G i) (hs i) (by positivity) v).trans_eq ?_
  rw [sum_add_distrib, mass, charge_mass]

omit [Fintype I] [DecidableEq I] in
theorem shrink_mass (τ : Weights V) {η : I → ℝ} (hη : ∀ i, 0 ≤ η i)
    (ht : ∀ i, ∑ v, |τ i v| ≤ 1 + η i) (i : I) :
    ∑ v, |normalized τ η i v| ≤ 1 := by
  have hp : 0 < 1 + η i := by linarith [hη i]
  simp only [normalized, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le), ← mul_sum]
  exact (mul_le_mul_of_nonneg_left (ht i) (inv_nonneg.mpr hp.le)).trans_eq
    (inv_mul_cancel₀ hp.ne')

omit [Fintype I] [DecidableEq I] in
theorem shrink_pay (τ : Weights V) {η : I → ℝ} (hη : ∀ i, 0 ≤ η i)
    (i : I) (f : V i → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ v, |normalized τ η i v| * f v) ≤ ∑ v, |τ i v| * f v := by
  have hp : 1 ≤ 1 + η i := le_add_of_nonneg_right (hη i)
  refine sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (hf v)
  rw [normalized, abs_mul, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hp))]
  exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hp)

omit [DecidableEq I] in
theorem active_distance (mass : ∀ i, ∑ v, μ i v = 1) (hs : ∀ i v, |σ i v| ≤ μ i v)
    (hδ : 0 ≤ δ) (small : ∀ i, Good (σ i) (r i) (δ/3)) :
    (∑ i, distance (normalized (active σ r δ A G) (fun _ ↦ Fintype.card K*(δ/3))) σ i) ≤
      (∑ i, missing (μ i) (G i)) + 2 * Fintype.card I * Fintype.card K * δ / 3 := by
  let η := (Fintype.card K:ℝ)*(δ/3)
  have hη : 0 ≤ η := by unfold η; positivity
  let τ := active σ r δ A G
  have hp (i : I) : distance (normalized τ (fun _ ↦ η)) σ i ≤ missing (μ i) (G i) + 2*η := by
    have e : distance τ σ i ≤ missing (μ i) (G i) + η :=
      empirical_error (μ i) (σ i) (r i) δ (A i) (G i) (hs i) hδ (small i)
    refine (normalized_distance μ σ τ (η := fun _ ↦ η) (fun _ ↦ hη) mass hs i).trans ?_
    have positive : 0 ≤ distance τ σ i := sum_nonneg fun _ _ ↦ abs_nonneg _
    refine (div_le_self (add_nonneg positive hη) (le_add_of_nonneg_right hη)).trans ?_
    linarith
  refine (sum_le_sum (s := univ) fun i _ ↦ hp i).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  unfold η
  ring

theorem empirical_bound [Nonempty H]
    (F : (∀ i, V i) → ℝ) (g : H → Components V) (W : H → (∀ i, V i) → ℝ)
    (mass : ∀ i, ∑ v, μ i v = 1) (hs : ∀ i v, |σ i v| ≤ μ i v)
    (diff : ∀ i v, μ i v = Q i v + σ i v) (hp : ∀ i v, 0 ≤ P i v) (hδ : 0 ≤ δ)
    (small : ∀ i, Good (σ i) (r i) (δ/3))
    (probe : ∀ i j, coeff (Q i) (r i) j ≤ coeff (P i) (r i) j + δ/3)
    (hF : ∀ x, |F x| ≤ 1) (cover : ∀ h x, |F x - span (g h) x| ≤ W h x)
    (left : ∀ h i y, Reproduces (r i) (A i) (G i) (g h i y))
    (right : ∀ h i y, Reproduces (r i) (A i) (G i) (slice (W h) i y)) :
    |integral σ F| ≤ value (observed P δ A) W + (∑ i, missing (μ i) (G i)) +
      2 * Fintype.card I * Fintype.card K * δ / 3 := by
  let τ := active σ r δ A G
  let η : I → ℝ := fun _ ↦ (Fintype.card K:ℝ)*(δ/3)
  have hη (i : I) : 0 ≤ η i := by unfold η; positivity
  let ρ := normalized τ η
  have hσ (i : I) : ∑ v, |σ i v| ≤ 1 :=
    (sum_le_sum fun v _ ↦ hs i v).trans_eq (mass i)
  have hρ : ∀ i, ∑ v, |ρ i v| ≤ 1 :=
    shrink_mass τ hη (active_mass μ σ r δ A G mass hs hδ)
  have hΛ (i : I) (v : V i) : 0 ≤ observed P δ A i v :=
    add_nonneg (hp i v) (charge_nonneg δ (A i) hδ v)
  have kill (h : H) : Kills ρ (g h) := by
    have kh : Kills τ (g h) := fun i y ↦
      annihilate (σ i) (r i) (δ/3) (A i) (G i) (g h i y) (left h i y)
    exact kh.scale (fun i ↦ (1+η i)⁻¹)
  rw [add_assoc]
  refine (charge_bound σ ρ _ F g W hσ hρ hΛ hF kill cover ?_).trans
    (add_le_add le_rfl (active_distance μ σ r δ A G mass hs hδ small))
  intro h i y
  have hf (v : V i) : 0 ≤ slice (W h) i y v := (abs_nonneg _).trans (cover h _)
  exact (shrink_pay τ hη i _ hf).trans (empirical (μ i) (Q i) (σ i) (P i) (r i) δ (A i) (G i)
    (hs i) (diff i) (hp i) (small i) (probe i) _ hf (right h i y))

theorem observed_bound [Nonempty H] {l : ℕ}
    {Z : I → Type*} [∀ i, Fintype (Z i)] (B : ∀ i, Fin l → V i)
    (φ : ∀ i, V i → Z i → ℝ) (p : H → ∀ i, Others V i → Z i → ℝ)
    (F : (∀ i, V i) → ℝ) (W : H → (∀ i, V i) → ℝ)
    (mass : ∀ i, ∑ v, μ i v = 1) (hs : ∀ i v, |σ i v| ≤ μ i v)
    (diff : ∀ i v, μ i v = Q i v + σ i v) (hδ : 0 ≤ δ)
    (repr : ∀ i z, Reproduces (r i) (A i) (G i) (fun v ↦ φ i v z))
    (small : ∀ i, Good (σ i) (r i) (δ/3))
    (probe : ∀ i j, |(l:ℝ)⁻¹ * (∑ b, r i (B i b) j) - coeff (Q i) (r i) j| ≤ δ/3)
    (hF : ∀ x, |F x| ≤ 1)
    (cover : ∀ h x, |F x - span (projected φ (p h)) x| ≤ W h x)
    (slices : ∀ h i y, ∃ q : Z i → ℝ, ∀ v, slice (W h) i y v = ∑ z, q z * φ i v z) :
    |integral σ F| ≤ value (observed (fun i ↦ charge (l:ℝ)⁻¹ (B i)) δ A) W +
      (∑ i, missing (μ i) (G i)) + 2 * Fintype.card I * Fintype.card K * δ / 3 := by
  refine empirical_bound μ Q σ _ r δ A G F (fun h ↦ projected φ (p h)) W mass hs diff
    (fun i ↦ charge_nonneg _ (B i) (by positivity)) hδ small ?_ hF cover ?_ ?_
  · intro i j
    rw [probe_identity]
    linarith [(abs_le.mp (probe i j)).1]
  · exact fun h i y ↦ linear _ _ _ (repr i) ⟨p h i y, fun _ ↦ rfl⟩
  · exact fun h i y ↦ linear _ _ _ (repr i) (slices h i y)

end Proofs.BeeKEM.Security.SignedAnchor.Product
