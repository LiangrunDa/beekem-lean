import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Proofs.BeeKEM.Security.MaskCalibration
open Matrix Finset
open scoped Matrix BigOperators

variable {I Ω : Type*} [Fintype I] [Fintype Ω] {α ρ : ℝ}

private theorem contraction (A : Matrix I I ℝ) (hA : ∀ i j, |A i j| ≤ α)
    (hr : (Fintype.card I : ℝ) * α ≤ ρ) (x : I → ℝ) :
    ∑ i, |(A *ᵥ x) i| ≤ ρ * ∑ i, |x i| := by
  have h (i : I) : |(A *ᵥ x) i| ≤ α * ∑ j, |x j| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
  refine (sum_le_sum fun i _ ↦ h i).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr (sum_nonneg fun _ _ ↦ abs_nonneg _)

variable [DecidableEq I]

private theorem solve (A : Matrix I I ℝ) (hA : ∀ i j, |A i j| ≤ α)
    (hr : (Fintype.card I : ℝ) * α ≤ ρ) (hlt : ρ < 1) (i₀ : I) :
    ∃ x, (1-A) *ᵥ x = Pi.single i₀ 1 ∧ ∑ i, |(A *ᵥ x) i| ≤ ρ / (1-ρ) := by
  have inj : Function.Injective (1-A).mulVecLin := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    rw [mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at hx
    have hc := contraction A hA hr x
    rw [← hx] at hc
    funext i
    have hsum : |x i| ≤ ∑ j, |x j| :=
      single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
    apply abs_eq_zero.mp
    exact le_antisymm (hsum.trans (le_of_not_gt fun h ↦
      (mul_lt_of_lt_one_left h hlt).not_ge hc)) (abs_nonneg _)
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp inj (Pi.single i₀ 1)
  rw [mulVecLin_apply] at hx
  refine ⟨x, hx, ?_⟩
  rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add] at hx
  have hnorm : ∑ i, |x i| ≤ 1 + ∑ i, |(A *ᵥ x) i| := by
    have single : ∑ i, |(Pi.single i₀ (1:ℝ)) i| = 1 := by
      rw [sum_eq_single i₀]
      · simp
      · intro j _ hne
        simp [Pi.single_eq_of_ne hne]
      · simp
    rw [← single, ← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ (congrArg abs (congrFun hx i)).le.trans (abs_add_le _ _)
  have hρ : 0 ≤ ρ :=
    (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hA i₀ i₀))).trans hr
  have hc := (contraction A hA hr x).trans (mul_le_mul_of_nonneg_left hnorm hρ)
  rw [le_div_iff₀ (sub_pos.mpr hlt)]
  linarith

variable [DecidableEq Ω] (φ : Ω → I → ℝ) (B : Finset Ω)

def mass : ℝ := 𝔼 z, if z ∈ B then (1 : ℝ) else 0

theorem mass_eq : mass B = (B.card : ℝ) / Fintype.card Ω := by
  rw [mass, Fintype.expect_eq_sum_div_card, ← sum_filter]
  simp

def badGram : Matrix I I ℝ :=
  Matrix.of fun i j ↦ 𝔼 z, if z ∈ B then φ z i * φ z j else 0

omit [Fintype I] [DecidableEq I] in
theorem entry (hφ : ∀ z i, |φ z i| ≤ 1) (i j : I) :
    |badGram φ B i j| ≤ mass B := by
  refine (abs_expect_le _ _).trans (expect_le_expect fun z _ ↦ ?_)
  by_cases h : z ∈ B
  · rw [ite_eq_left h, ite_eq_left h, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hφ z i)).trans (hφ z j)
  · simp [h]

def weight (x : I → ℝ) (z : Ω) : ℝ := if z ∈ B then 0 else φ z ⬝ᵥ x

theorem moments (ortho : ∀ i j, (𝔼 z, φ z i * φ z j) = if i = j then 1 else 0)
    (x : I → ℝ) (i : I) :
    (𝔼 z, weight φ B x z * φ z i) = ((1 - badGram φ B) *ᵥ x) i := by
  have h (j : I) : (1 - badGram φ B) i j =
      𝔼 z, if z ∈ B then 0 else φ z i * φ z j := by
    rw [Matrix.sub_apply, Matrix.one_apply, ← ortho, badGram, of_apply, ← expect_sub_distrib]
    refine expect_congr rfl fun z _ ↦ ?_
    by_cases hz : z ∈ B <;> simp [hz]
  simp only [mulVec, dotProduct, h, expect_mul, ← expect_sum_comm]
  refine expect_congr rfl fun z _ ↦ ?_
  by_cases hz : z ∈ B
  · simp [weight, hz]
  · simp only [weight, hz, ↓reduceIte, dotProduct, sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring

theorem deviation (i₀ : I) (one : ∀ z, φ z i₀ = 1) (hφ : ∀ z i, |φ z i| ≤ 1)
    (x : I → ℝ) (hx : (1 - badGram φ B) *ᵥ x = Pi.single i₀ 1)
    (z : Ω) (hz : z ∉ B) :
    |weight φ B x z - 1| ≤ ∑ i, |(badGram φ B *ᵥ x) i| := by
  rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add] at hx
  have hw : weight φ B x z = 1 + φ z ⬝ᵥ (badGram φ B *ᵥ x) := by
    rw [weight, ite_eq_right hz]
    conv_lhs => rw [hx, dotProduct_add, dotProduct_single, one, mul_one]
  rw [hw, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hφ z i)

theorem calibrate (i₀ : I) (one : ∀ z, φ z i₀ = 1) (hφ : ∀ z i, |φ z i| ≤ 1)
    (ortho : ∀ i j, (𝔼 z, φ z i * φ z j) = if i = j then 1 else 0)
    (hρ : (Fintype.card I : ℝ) * mass B ≤ ρ) (small : ρ < 1/2) :
    ∃ w : Ω → ℝ, (∀ z, 0 ≤ w z) ∧ (𝔼 z, w z) = 1 ∧
      (∀ z ∈ B, w z = 0) ∧
      (∀ z ∉ B, |w z - 1| ≤ ρ/(1-ρ)) ∧
      (∀ i, (𝔼 z, w z * φ z i) = if i = i₀ then 1 else 0) := by
  obtain ⟨x, hx, hnorm⟩ := solve _ (entry φ B hφ) hρ (by linarith) i₀
  have hm (i : I) : (𝔼 z, weight φ B x z * φ z i) = if i = i₀ then 1 else 0 := by
    rw [moments φ B ortho, hx, Pi.single_apply]
  have hd (z : Ω) (hz : z ∉ B) : |weight φ B x z - 1| ≤ ρ/(1-ρ) :=
    (deviation φ B i₀ one hφ x hx z hz).trans hnorm
  refine ⟨weight φ B x, ?_, ?_, fun z hz ↦ by simp [weight, hz], hd, hm⟩
  · intro z
    by_cases hz : z ∈ B
    · simp [weight, hz]
    · have h : ρ/(1-ρ) < 1 := by
        rw [div_lt_iff₀ (by linarith : 0 < 1-ρ)]
        linarith
      linarith [(abs_le.mp (hd z hz)).1]
  · simpa only [one, mul_one, ↓reduceIte] using hm i₀

theorem directory (i₀ : I) (one : ∀ z, φ z i₀ = 1) (hφ : ∀ z i, |φ z i| ≤ 1)
    (ortho : ∀ i j, (𝔼 z, φ z i * φ z j) = if i = j then 1 else 0)
    {k : ℕ} (size : Fintype.card I ≤ k) (bad : mass B ≤ α)
    (small : α < 1 / (2 * (k : ℝ))) :
    ∃ w : Ω → ℝ, (∀ z, 0 ≤ w z ∧ w z ≤ 1 + k*α/(1-k*α)) ∧ (𝔼 z, w z) = 1 ∧
      (∀ z ∈ B, w z = 0) ∧
      (∀ z ∉ B, |w z - 1| ≤ k*α/(1-k*α)) ∧
      (∀ i, (𝔼 z, w z * φ z i) = if i = i₀ then 1 else 0) := by
  have hk : 0 < (k : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨i₀⟩) size)
  have ha : 0 ≤ α := ((abs_nonneg _).trans (entry φ B hφ i₀ i₀)).trans bad
  have hr : (Fintype.card I : ℝ) * mass B ≤ k*α :=
    (mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) ha)
  have hl : (k : ℝ)*α < 1/2 := by
    have := (lt_div_iff₀ (mul_pos (by norm_num) hk)).mp small
    linarith
  obtain ⟨w, hw, mean, hb, hd, hm⟩ := calibrate φ B i₀ one hφ ortho hr hl
  refine ⟨w, fun z ↦ ⟨hw z, ?_⟩, mean, hb, hd, hm⟩
  by_cases hz : z ∈ B
  · rw [hb z hz]
    exact add_nonneg zero_le_one
      (div_nonneg (mul_nonneg hk.le ha) (by linarith))
  · linarith [(abs_le.mp (hd z hz)).2]

end Proofs.BeeKEM.Security.MaskCalibration
