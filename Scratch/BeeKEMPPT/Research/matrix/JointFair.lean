import Scratch.BeeKEMPPT.Research.matrix.JointObserved

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor.Payment
open Finset
open scoped Classical

variable {S V Z N K : Type*} [Fintype S] [Fintype V] [Fintype Z] [Fintype N] [Fintype K]

def test (Ω : S → V → ℝ) (B : V → V → ℝ) (s t : S) :=
  min 1 (joint (Ω s) (Ω t) B)

omit [Fintype S] in
theorem test_range (Ω : S → V → ℝ) (B : V → V → ℝ) (hΩ : ∀ s x, 0 ≤ Ω s x)
    (hB : ∀ x y, 0 ≤ B x y) (s t : S) : test Ω B s t ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg (hΩ s x) (hΩ t y)) (hB x y)), min_le_left _ _⟩

theorem sample_second [Nonempty N]
    (q : S → ℝ) (positive : ∀ s, 0 ≤ q s) (unit : ∑ s, q s = 1)
    (σ f : V → ℝ) (φ : V → Z → ℝ) (B : V → V → ℝ)
    (X : S → N → V) (d : S → N → ℝ) (hd : ∀ s b, |d s b| ≤ 1)
    (r : S → V → K → ℝ) (G : S → V → Bool) (A : S → K → V)
    (δ : ℝ) (hδ : 0 ≤ δ) (hf : ∀ v, |f v| ≤ 1)
    (marg : ∀ b v, (∑ s, q s * (if X s b = v then d s b else 0)) = σ v)
    (repr : ∀ s z, Reproduces (r s) (A s) (G s) (fun v ↦ φ v z))
    (cover : ∀ s t, Covers (weights (X s) (A s) δ) (weights (X t) (A t) δ) f φ B) :
    (read σ f)^2 ≤ joint q q (test (fun s ↦ weights (X s) (A s) δ) B) +
      2 * read q (fun s ↦ loss (data (X s)) (directed (X s) (d s)) (r s) (G s) δ) :=
  second_moment q positive unit σ f φ B _ _ r G A δ hδ hf (fun s ↦ data_mass (X s))
    (fun s ↦ directed_bound (X s) (d s) (hd s)) (unbiased q X d σ marg) repr cover

theorem exchange (α β : V → ℝ) (B : V → V → ℝ) :
    joint α β B = read β (fun y ↦ read α (fun x ↦ B x y)) := by
  rw [joint, sum_comm]
  simp only [read, mul_sum, mul_comm (α _) (β _), mul_assoc]

theorem mean_pair (q : S → ℝ) (Ω : S → V → ℝ) (M : V → ℝ) (B : V → V → ℝ)
    (h : ∀ v, ∑ s, q s * Ω s v = M v) :
    joint q q (fun s t ↦ joint (Ω s) (Ω t) B) = joint M M B := by
  have e (s : S) : read q (fun t ↦ joint (Ω s) (Ω t) B) = joint (Ω s) M B := by
    simp_rw [exchange]
    exact average_read q Ω M _ h
  rw [iterated]
  simp_rw [e, iterated]
  exact average_read q Ω M _ h

omit [Fintype V] in
theorem average_table [Nonempty N] (q : S → ℝ) (Q : V → ℝ)
    (X : S → N → V) (A : S → K → V) (δ : ℝ)
    (hx : Marginals Q q X) (ha : Marginals Q q A) (v : V) :
    (∑ s, q s * weights (X s) (A s) δ v) =
      (1 + Fintype.card K * δ) * Q v := by
  simp only [weights, probeCost, data, mul_add, sum_add_distrib]
  rw [charge_mean Q q _ X hx, charge_mean Q q δ A ha,
    mul_inv_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne', add_mul]

theorem fair [Nonempty N] (q : S → ℝ) (positive : ∀ s, 0 ≤ q s) (unit : ∑ s, q s = 1)
    (Q : V → ℝ) (X : S → N → V) (A : S → K → V) (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : Marginals Q q X) (ha : Marginals Q q A) (B : V → V → ℝ) :
    joint q q (test (fun s ↦ weights (X s) (A s) δ) B) ≤
      min 1 (joint Q Q B) + ((1 + Fintype.card K * δ)^2 - 1) := by
  let β := 1 + Fintype.card K * δ
  let Ω := fun s ↦ weights (X s) (A s) δ
  have one : joint q q (test Ω B) ≤ 1 := by
    calc
      _ ≤ ∑ s, ∑ t, q s * q t := sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦
        mul_le_of_le_one_right (mul_nonneg (positive s) (positive t)) (min_le_left _ _)
      _ = 1 := by simp only [← mul_sum, unit, mul_one]
  have raw : joint q q (test Ω B) ≤ β^2 * joint Q Q B := by
    refine le_trans ?_ (le_of_eq (?_ : joint q q (fun s t ↦ joint (Ω s) (Ω t) B) = _))
    · exact sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (positive s) (positive t))
    · rw [mean_pair q Ω (fun x ↦ β * Q x) B (average_table q Q X A δ hx ha)]
      simp only [joint, mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have pos : 0 ≤ β^2-1 := by
    have : 1 ≤ β := le_add_of_nonneg_right (by positivity)
    nlinarith
  change _ ≤ min 1 (joint Q Q B) + (β^2 - 1)
  rcases le_total 1 (joint Q Q B) with hi | lo
  · rw [min_eq_left hi]
    exact one.trans (le_add_of_nonneg_right pos)
  · rw [min_eq_right lo]
    exact raw.trans (by nlinarith [mul_nonneg pos (sub_nonneg.mpr lo)])

end Proofs.BeeKEM.Security.SignedAnchor.Payment
