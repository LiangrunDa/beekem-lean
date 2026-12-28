import Scratch.BeeKEMPPT.Research.matrix.SignedLocal

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor.Product
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} [∀ i, Fintype (V i)]
    (μ σ τ : Weights V) (F : (∀ i, V i) → ℝ) (g : Components V)

def residual := integral μ (fun x ↦ |F x - span g x|)

theorem remainder {c : ℝ} (ht : ∀ i v, |τ i v| ≤ c * μ i v) (h : Kills τ g) :
    |integral τ F| ≤ c^(Fintype.card I) * residual μ F g := by
  have htens (x : ∀ i, V i) : |tensor τ x| ≤ c^(Fintype.card I) * tensor μ x := by
    rw [tensor, abs_prod]
    refine (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ ht i (x i))).trans_eq ?_
    rw [prod_mul_distrib, prod_const, card_univ]
    rfl
  have eq : integral τ F = integral τ (fun x ↦ F x - span g x) := by
    rw [← sub_zero (integral τ F), ← killed τ g h]
    simp only [integral, mul_sub, sum_sub_distrib]
  rw [eq, residual, integral, integral, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (htens x) (abs_nonneg _)

theorem estimate {η : ℝ} (hη : 0 ≤ η) (mass : ∀ i, ∑ v, μ i v = 1)
    (hs : ∀ i v, |σ i v| ≤ μ i v) (ht : ∀ i v, |τ i v| ≤ (1+η)*μ i v)
    (hF : ∀ x, |F x| ≤ 1) (h : Kills τ g) :
    |integral σ F| ≤ (1+η)^(Fintype.card I) * residual μ F g +
      (1+η)^(Fintype.card I-1) * ∑ i, distance τ σ i := by
  let M : Weights V := fun i v ↦ (1+η)*μ i v
  have hm (i : I) : ∑ v, M i v = 1+η := by
    simp only [M, ← mul_sum, mass, mul_one]
  have hc (i : I) (v : V i) : |σ i v| ≤ M i v :=
    (hs i v).trans (le_mul_of_one_le_left ((abs_nonneg _).trans (hs i v))
      (le_add_of_nonneg_right hη))
  calc
    _ = |integral τ F - (integral τ F - integral σ F)| := by rw [sub_sub_cancel]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add (remainder μ τ F g ht h)
      (replace τ σ M hm ht hc F hF))

def normalized (η : I → ℝ) : Weights V :=
  fun i v ↦ (1+η i)⁻¹ * τ i v

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] in
theorem normalized_dominate {η : I → ℝ} (hη : ∀ i, 0 ≤ η i)
    (ht : ∀ i v, |τ i v| ≤ (1+η i)*μ i v) (i : I) (v : V i) :
    |normalized τ η i v| ≤ μ i v := by
  have hp : 0 < 1+η i := by linarith [hη i]
  rw [normalized, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (mul_le_mul_of_nonneg_left (ht i v) (inv_nonneg.mpr hp.le)).trans_eq
    (inv_mul_cancel_left₀ hp.ne' _)

omit [Fintype I] [DecidableEq I] in
theorem normalized_distance {η : I → ℝ} (hη : ∀ i, 0 ≤ η i)
    (mass : ∀ i, ∑ v, μ i v = 1) (hs : ∀ i v, |σ i v| ≤ μ i v) (i : I) :
    distance (normalized τ η) σ i ≤ (distance τ σ i + η i)/(1+η i) := by
  have hp : 0 < 1+η i := by linarith [hη i]
  calc
    _ ≤ ∑ v, (1+η i)⁻¹ * (|τ i v - σ i v| + η i * μ i v) := by
      refine sum_le_sum fun v _ ↦ ?_
      have eq : normalized τ η i v - σ i v =
          (1+η i)⁻¹ * (τ i v - σ i v - η i * σ i v) := by
        rw [show τ i v - σ i v - η i * σ i v = τ i v - (1+η i) * σ i v by ring,
          mul_sub, inv_mul_cancel_left₀ hp.ne']
        rfl
      rw [eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl ?_))
        (inv_nonneg.mpr hp.le)
      rw [abs_mul, abs_of_nonneg (hη i)]
      exact mul_le_mul_of_nonneg_left (hs i v) (hη i)
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, mass, mul_one, inv_mul_eq_div]
      rfl

theorem additive {η : I → ℝ} (hη : ∀ i, 0 ≤ η i) (mass : ∀ i, ∑ v, μ i v = 1)
    (hs : ∀ i v, |σ i v| ≤ μ i v) (ht : ∀ i v, |τ i v| ≤ (1+η i)*μ i v)
    (hF : ∀ x, |F x| ≤ 1) (h : Kills τ g) :
    |integral σ F| ≤ residual μ F g + ∑ i, (distance τ σ i + η i)/(1+η i) := by
  have hn (i : I) (v : V i) : |normalized τ η i v| ≤ (1+(0:ℝ))*μ i v := by
    simpa only [add_zero, one_mul] using normalized_dominate μ τ hη ht i v
  have bound := estimate μ σ (normalized τ η) F g le_rfl mass hs hn hF
    (h.scale (fun i ↦ (1+η i)⁻¹))
  simp only [add_zero, one_pow, one_mul] at bound
  exact bound.trans (add_le_add le_rfl (sum_le_sum fun i _ ↦ normalized_distance μ σ τ hη mass hs i))

theorem uniform {η : ℝ} (hη : 0 ≤ η) (mass : ∀ i, ∑ v, μ i v = 1)
    (hs : ∀ i v, |σ i v| ≤ μ i v) (ht : ∀ i v, |τ i v| ≤ (1+η)*μ i v)
    (hF : ∀ x, |F x| ≤ 1) (h : Kills τ g) :
    |integral σ F| ≤ residual μ F g + ((∑ i, distance τ σ i) + Fintype.card I*η)/(1+η) := by
  have bound := additive μ σ τ F g (η := fun _ ↦ η) (fun _ ↦ hη) mass hs ht hF h
  simpa only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] using bound

end Proofs.BeeKEM.Security.SignedAnchor.Product
