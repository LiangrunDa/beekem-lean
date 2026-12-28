import Scratch.BeeKEMPPT.Research.matrix.SignedAnchor

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor
open Finset
open scoped Classical

variable {I V X : Type*} [Fintype I] [Fintype V] [Fintype X]
    (μ : V → ℝ) (ν : X → ℝ) (σ : V → ℝ)
    (r : X → V → I → ℝ) (δ : ℝ) (A : X → I → V) (G : X → V → Bool)

def Marginals : Prop :=
  ∀ i v, (∑ x, if A x i = v then ν x else 0) = μ v

def tau (v : V) := ∑ x, ν x * localWeight σ (r x) δ (A x) (G x) v

def badColumn := ∑ x, ν x * ∑ v, if G x v then 0 else μ v

def badGroup := ∑ x, if Good σ (r x) δ then 0 else ν x

theorem exact_mean (φ : V → ℝ)
    (repr : ∀ x v, (∑ i, r x v i * φ (A x i)) = if G x v then φ v else 0) :
    ∑ v, tau ν σ r δ A G v * φ v = 0 := by
  simp only [tau, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum]
  exact sum_eq_zero fun x _ ↦ by rw [annihilate σ (r x) δ (A x) (G x) φ (repr x), mul_zero]

private theorem weighted_abs (hν : ∀ x, 0 ≤ ν x) (f g : X → ℝ)
    (h : ∀ x, |f x| ≤ g x) : |∑ x, ν x * f x| ≤ ∑ x, ν x * g x := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hν x)]
  exact mul_le_mul_of_nonneg_left (h x) (hν x)

omit [Fintype V] in
theorem charge_mean (marg : Marginals μ ν A) (v : V) :
    (∑ x, ν x * charge δ (A x) v) = ((Fintype.card I:ℝ) * δ) * μ v := by
  unfold charge
  simp only [mul_sum]
  rw [sum_comm]
  have one (i : I) : (∑ x, ν x * (if A x i = v then δ else 0)) = μ v * δ := by
    rw [← marg i v, sum_mul]
    simp only [mul_ite, ite_mul, zero_mul, mul_zero]
  simp only [one, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem dominate (bound : ∀ v, |σ v| ≤ μ v) (hν : ∀ x, 0 ≤ ν x)
    (norm : ∑ x, ν x = 1) (hδ : 0 ≤ δ) (marg : Marginals μ ν A) (v : V) :
    |tau ν σ r δ A G v| ≤ (1 + (Fintype.card I:ℝ)*δ) * μ v := by
  refine (weighted_abs ν hν _ _ fun x ↦
    local_dominate σ (r x) δ (A x) (G x) bound hδ v).trans ?_
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, norm, charge_mean μ ν δ A marg, add_mul]

omit [Fintype X] in
private theorem row_error (mass : ∑ v, μ v = 1) (bound : ∀ v, |σ v| ≤ μ v)
    (hδ : 0 ≤ δ) (x : X) :
    (∑ v, |localWeight σ (r x) δ (A x) (G x) v - σ v|) ≤
      (∑ v, if G x v then 0 else μ v) + (if Good σ (r x) δ then 0 else 1) +
      (Fintype.card I:ℝ)*δ := by
  refine (sum_le_sum (s := univ) fun v _ ↦
    local_error σ (r x) δ (A x) (G x) bound hδ v).trans ?_
  simp only [sum_add_distrib, charge_mass]
  split <;> simp [mass]

theorem error (mass : ∑ v, μ v = 1) (bound : ∀ v, |σ v| ≤ μ v)
    (hν : ∀ x, 0 ≤ ν x) (norm : ∑ x, ν x = 1) (hδ : 0 ≤ δ) :
    (∑ v, |tau ν σ r δ A G v - σ v|) ≤
      badColumn μ ν G + badGroup ν σ r δ + (Fintype.card I:ℝ)*δ := by
  calc
    _ ≤ ∑ v, ∑ x, ν x * |localWeight σ (r x) δ (A x) (G x) v - σ v| := by
      refine sum_le_sum fun v _ ↦ ?_
      have shift : tau ν σ r δ A G v - σ v =
          ∑ x, ν x * (localWeight σ (r x) δ (A x) (G x) v - σ v) := by
        simp only [tau, mul_sub, sum_sub_distrib, ← sum_mul, norm, one_mul]
      rw [shift]
      exact weighted_abs ν hν _ _ fun _ ↦ le_rfl
    _ = ∑ x, ν x * ∑ v, |localWeight σ (r x) δ (A x) (G x) v - σ v| := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ x, ν x * ((∑ v, if G x v then 0 else μ v) +
        (if Good σ (r x) δ then 0 else 1) + (Fintype.card I:ℝ)*δ) :=
      sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
        (row_error μ σ r δ A G mass bound hδ x) (hν x)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, badColumn, badGroup, mul_ite, mul_zero, mul_one]
      rw [← sum_mul, norm, one_mul]

theorem corrected {Z : Type*} (φ : V → Z → ℝ)
    (mass : ∑ v, μ v = 1) (bound : ∀ v, |σ v| ≤ μ v)
    (hν : ∀ x, 0 ≤ ν x) (norm : ∑ x, ν x = 1)
    (hδ : 0 ≤ δ) (marg : Marginals μ ν A)
    (repr : ∀ x v, G x v = true → ∀ z, φ v z = ∑ i, r x v i * φ (A x i) z)
    (zero : ∀ x v, G x v = false → ∀ i, r x v i = 0) :
    (∀ z, ∑ v, tau ν σ r δ A G v * φ v z = 0) ∧
    (∀ v, |tau ν σ r δ A G v| ≤ (1 + (Fintype.card I:ℝ)*δ) * μ v) ∧
    (∑ v, |tau ν σ r δ A G v - σ v|) ≤
      badColumn μ ν G + badGroup ν σ r δ + (Fintype.card I:ℝ)*δ := by
  refine ⟨?_, dominate μ ν σ r δ A G bound hν norm hδ marg,
    error μ ν σ r δ A G mass bound hν norm hδ⟩
  intro z
  refine exact_mean ν σ r δ A G (fun v ↦ φ v z) fun x v ↦ ?_
  cases h : G x v with
  | true => exact (repr x v h z).symm
  | false => simp only [zero x v h, zero_mul, sum_const_zero, Bool.false_eq_true, ite_false]

end Proofs.BeeKEM.Security.SignedAnchor
