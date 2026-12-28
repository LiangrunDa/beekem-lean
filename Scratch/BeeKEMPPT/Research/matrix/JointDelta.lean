import Scratch.BeeKEMPPT.Research.matrix.JointFair

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor.Payment
open Finset
open scoped Classical

section support
variable {V Z N K : Type*} [Fintype Z] [Fintype N] [Fintype K]
    (X Y : N → V) (A D : K → V) (δ : ℝ)

def Listed (x : V) := (∃ b, X b = x) ∨ ∃ i, A i = x

theorem listed (x : V) (hx : weights X A δ x ≠ 0) : Listed X A x := by
  by_contra h
  have a (b : N) : X b ≠ x := fun e ↦ h (.inl ⟨b,e⟩)
  have b (j : K) : A j ≠ x := fun e ↦ h (.inr ⟨j,e⟩)
  exact hx (by simp [weights, probeCost, data, charge, a, b])

theorem observed_cover (f : V → ℝ) (φ : V → Z → ℝ) (B : V → V → ℝ)
    (p q : Z → ℝ) (cover : ∀ x y, Listed X A x → Listed Y D y →
      |err f φ p x * err f φ q y| ≤ B x y) :
    Covers (weights X A δ) (weights Y D δ) f φ B :=
  ⟨p,q, fun x y hx hy ↦ cover x y (listed X A δ x hx) (listed Y D δ y hy)⟩

end support

section outer
variable {T U V : Type*} [Fintype T] [Fintype U] [Fintype V]

theorem half_gap (R Q σ f : V → ℝ) (hs : ∀ v, σ v = (R v - Q v)/2) :
    read R f - read Q f = 2*read σ f := by
  rw [read, read, read, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [hs]
  ring

theorem mean_square (a : T → ℝ) (ha : ∀ t, 0 ≤ a t) (unit : ∑ t, a t = 1)
    (f : T → ℝ) : (read a f)^2 ≤ read a (fun t ↦ (f t)^2) := by
  let m := read a f
  have h : 0 ≤ ∑ t, a t * (f t - m)^2 :=
    sum_nonneg fun t _ ↦ mul_nonneg (ha t) (sq_nonneg _)
  have eq (t : T) : a t * (f t - m)^2 =
      a t * (f t)^2 - 2*m*(a t * f t) + a t * m^2 := by ring
  simp only [eq, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, unit, one_mul] at h
  change m^2 ≤ ∑ t, a t * (f t)^2
  change 0 ≤ (∑ t, a t * (f t)^2) - 2*m*m + m^2 at h
  nlinarith

theorem aggregate (a : T → ℝ) (b : U → ℝ)
    (ha : ∀ t, 0 ≤ a t) (hu : ∑ t, a t = 1) (hb : ∀ u, 0 ≤ b u) (hv : ∑ u, b u = 1)
    (signal price loss : T → ℝ) (price' cost : U → ℝ) (ρ : ℝ)
    (step : ∀ t, (signal t)^2 ≤ price t + 2 * loss t)
    (ref : ∀ u, price' u ≤ min 1 (cost u) + ρ) :
    (2 * read a signal)^2 ≤ 4 * (read b (fun u ↦ min 1 (cost u)) +
      (read a price - read b price') + 2 * read a loss + ρ) := by
  have h₁ : (read a signal)^2 ≤ read a price + 2 * read a loss := by
    refine (mean_square a ha hu signal).trans ((sum_le_sum (s := univ)
      fun t _ ↦ mul_le_mul_of_nonneg_left (step t) (ha t)).trans_eq ?_)
    simp only [read, mul_add, sum_add_distrib, mul_sum, mul_left_comm (a _) (2:ℝ)]
  have h₂ : read b price' ≤ read b (fun u ↦ min 1 (cost u)) + ρ := by
    refine (sum_le_sum (s := univ)
      fun u _ ↦ mul_le_mul_of_nonneg_left (ref u) (hb u)).trans_eq ?_
    simp only [read, mul_add, sum_add_distrib, ← sum_mul, hv, one_mul]
  nlinarith

end outer
end Proofs.BeeKEM.Security.SignedAnchor.Payment
