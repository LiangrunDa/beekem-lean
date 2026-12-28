import Scratch.BeeKEMPPT.Research.matrix.EmpiricalDomination

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor.Payment
open Finset

variable {V Y Z : Type*} [Fintype V] [Fintype Y] [Fintype Z]

def read (α f : V → ℝ) := ∑ x, α x * f x

def joint (Ω : V → ℝ) (Λ : Y → ℝ) (B : V → Y → ℝ) :=
  ∑ x, ∑ y, (Ω x * Λ y) * B x y

def err (f : V → ℝ) (φ : V → Z → ℝ) (p : Z → ℝ) (v : V) :=
  f v - ∑ z, p z * φ v z

def Covers (Ω Λ f : V → ℝ) (φ : V → Z → ℝ) (B : V → V → ℝ) : Prop :=
  ∃ p q, ∀ x y, Ω x ≠ 0 → Λ y ≠ 0 → |err f φ p x * err f φ q y| ≤ B x y

omit [Fintype V] in

theorem peel (f : V → ℝ) (φ : V → Z → ℝ) (p q : Z → ℝ) (x y : V) :
    f x * f y - ((∑ z, p z * φ x z) * f y + err f φ p x * (∑ z, q z * φ y z)) =
      err f φ p x * err f φ q y := by
  unfold err
  ring

theorem cancel (ρ f : V → ℝ) (φ : V → Z → ℝ) (p : Z → ℝ)
    (kill : ∀ z, read ρ (fun x ↦ φ x z) = 0) :
    read ρ f = read ρ (err f φ p) := by
  have h : (∑ x, ρ x * ∑ z, p z * φ x z) = 0 := by
    simp only [mul_sum, mul_left_comm (ρ _) (p _)]
    rw [sum_comm]
    simp_rw [← mul_sum]
    exact sum_eq_zero fun z _ ↦ by rw [show ∑ x, ρ x * φ x z = 0 from kill z, mul_zero]
  simp only [read, err, mul_sub, sum_sub_distrib, h, sub_zero]

theorem read_product (α f : V → ℝ) (β g : Y → ℝ) :
    read α f * read β g = joint α β (fun x y ↦ f x * g y) := by
  simp only [read, joint, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem pay (ρ π Ω Λ f : V → ℝ) (φ : V → Z → ℝ) (B : V → V → ℝ)
    (hr : ∀ v, |ρ v| ≤ Ω v) (hp : ∀ v, |π v| ≤ Λ v)
    (kr : ∀ z, read ρ (fun x ↦ φ x z) = 0) (kp : ∀ z, read π (fun x ↦ φ x z) = 0)
    (cover : Covers Ω Λ f φ B) :
    |read ρ f * read π f| ≤ joint Ω Λ B := by
  obtain ⟨p,q,c⟩ := cover
  rw [cancel ρ f φ p kr, cancel π f φ q kp, read_product]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
  by_cases hx : Ω x = 0
  · have hx' := abs_nonpos_iff.mp ((hr x).trans_eq hx)
    simp [hx, hx']
  by_cases hy : Λ y = 0
  · have hy' := abs_nonpos_iff.mp ((hp y).trans_eq hy)
    simp [hy, hy']
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (hr x) (hp y) (abs_nonneg _) ((abs_nonneg _).trans (hr x)))
    (c x y hx hy) (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hr x))
      ((abs_nonneg _).trans (hp y)))

theorem read_abs (α f : V → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |read α f| ≤ ∑ x, |α x| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x)

theorem read_error (α ρ f : V → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |read α f - read ρ f| ≤ ∑ x, |ρ x - α x| := by
  rw [abs_sub_comm, read, read, ← sum_sub_distrib]
  simp only [← sub_mul]
  exact read_abs _ f hf

theorem scalar {a b u v W d e : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hd : |a-u| ≤ d) (he : |b-v| ≤ e) (payoff : |u*v| ≤ W) :
    |a*b| ≤ min 1 W + d + e := by
  have d0 := (abs_nonneg _).trans hd
  have e0 := (abs_nonneg _).trans he
  have hu : |a| ≤ min 1 |u| + d := by
    rw [← min_add_add_right]
    refine le_min (ha.trans (le_add_of_nonneg_right d0)) ?_
    exact (by simpa using abs_sub_le a u 0 : |a| ≤ |a-u| + |u|).trans
      (by rw [add_comm]; exact add_le_add le_rfl hd)
  have hv : |b| ≤ |v| + e :=
    (by simpa using abs_sub_le b v 0 : |b| ≤ |b-v| + |v|).trans
      (by rw [add_comm]; exact add_le_add le_rfl he)
  have hu0 : 0 ≤ min 1 |u| := le_min zero_le_one (abs_nonneg _)
  rw [abs_mul, add_assoc, ← min_add_add_right]
  refine le_min (((mul_le_of_le_one_right (abs_nonneg _) hb).trans ha).trans
    (le_add_of_nonneg_right (add_nonneg d0 e0))) ?_
  calc
    _ ≤ (min 1 |u| + d) * |b| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    _ ≤ min 1 |u| * (|v| + e) + d := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hv hu0) (mul_le_of_le_one_right d0 hb)
    _ ≤ W + (d+e) := by
      rw [mul_add, add_assoc]
      rw [abs_mul] at payoff
      have h₁ := (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) |u|)
        (abs_nonneg v)).trans payoff
      have h₂ := mul_le_of_le_one_left e0 (min_le_left (1:ℝ) |u|)
      linarith

end Proofs.BeeKEM.Security.SignedAnchor.Payment
