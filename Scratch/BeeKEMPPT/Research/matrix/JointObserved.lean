import Scratch.BeeKEMPPT.Research.matrix.JointSecond

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor.Payment
open Finset
open scoped Classical

variable {V Y Z C N K : Type*} [Fintype V] [Fintype Y] [Fintype Z] [Fintype N] [Fintype K]

def relation (R : V → V → Prop) [∀ x y, Decidable (R x y)] (x y : V) : ℝ :=
  if R x y then 1 else 0

def matching [DecidableEq C] (label : V → C) := relation (fun x y ↦ label x = label y)

omit [Fintype V] in
theorem by_relation (Ω Λ f : V → ℝ) (φ : V → Z → ℝ)
    (R : V → V → Prop) [∀ x y, Decidable (R x y)] (p q : Z → ℝ)
    (left : ∀ x, Ω x ≠ 0 → |err f φ p x| ≤ 1)
    (right : ∀ y, Λ y ≠ 0 → |err f φ q y| ≤ 1)
    (both : ∀ x y, Ω x ≠ 0 → Λ y ≠ 0 → err f φ p x ≠ 0 → err f φ q y ≠ 0 → R x y) :
    Covers Ω Λ f φ (relation R) := by
  refine ⟨p,q, fun x y hx hy ↦ ?_⟩
  unfold relation
  split
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (right y hy)).trans (left x hx)
  next hn =>
    by_cases hl : err f φ p x = 0
    · simp [hl]
    have hr : err f φ q y = 0 := by
      by_contra he
      exact hn (both x y hx hy hl he)
    simp [hr]

omit [Fintype V] in
theorem by_label [DecidableEq C] (Ω Λ f : V → ℝ) (φ : V → Z → ℝ)
    (label : V → C) (c : C) (p q : Z → ℝ)
    (left : ∀ x, Ω x ≠ 0 → |err f φ p x| ≤ 1)
    (right : ∀ y, Λ y ≠ 0 → |err f φ q y| ≤ 1)
    (cl : ∀ x, Ω x ≠ 0 → err f φ p x ≠ 0 → label x = c)
    (cr : ∀ y, Λ y ≠ 0 → err f φ q y ≠ 0 → label y = c) :
    Covers Ω Λ f φ (matching label) :=
  by_relation Ω Λ f φ _ p q left right fun x y hx hy ex ey ↦ (cl x hx ex).trans (cr y hy ey).symm

theorem label_bound [DecidableEq C] (label : V → C) (Q : V → ℝ) (hQ : ∀ x, 0 ≤ Q x)
    (mass : ∑ x, Q x = 1) {r : ℝ}
    (rate : ∀ x, (∑ y, if label x = label y then Q y else 0) ≤ r) :
    joint Q Q (matching label) ≤ r := by
  calc
    _ = ∑ x, Q x * ∑ y, if label x = label y then Q y else 0 := by
      simp only [joint, matching, relation, mul_ite, mul_one, mul_zero, mul_sum]
    _ ≤ ∑ x, Q x * r := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (rate x) (hQ x)
    _ = r := by rw [← sum_mul, mass, one_mul]

theorem iterated (Ω : V → ℝ) (Λ : Y → ℝ) (B : V → Y → ℝ) :
    joint Ω Λ B = read Ω (fun x ↦ read Λ (B x)) := by
  simp only [joint, read, mul_assoc, mul_sum]

def data (X : N → V) := charge (Fintype.card N:ℝ)⁻¹ X

def weights (X : N → V) (A : K → V) (δ : ℝ) := probeCost (data X) δ A

def scan (X : N → V) (A : K → V) (δ : ℝ) (f : V → ℝ) :=
  (Fintype.card N:ℝ)⁻¹ * ∑ b, f (X b) + δ * ∑ j, f (A j)

theorem read_weights (X : N → V) (A : K → V) (δ : ℝ) (f : V → ℝ) :
    read (weights X A δ) f = scan X A δ f := by
  simp only [read, weights, data, probeCost, add_mul, sum_add_distrib, charge_integral,
    scan, mul_sum]

theorem pair_scan (X Y : N → V) (A D : K → V) (δ : ℝ) (B : V → V → ℝ) :
    joint (weights X A δ) (weights Y D δ) B =
      scan X A δ (fun x ↦ scan Y D δ (B x)) := by
  rw [iterated]
  simp_rw [read_weights]

theorem data_mass [Nonempty N] (X : N → V) : ∑ v, data X v = 1 := by
  rw [data, charge_mass, mul_inv_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne']

def directed (X : N → V) (d : N → ℝ) (v : V) :=
  ∑ b, if X b = v then (Fintype.card N:ℝ)⁻¹ * d b else 0

omit [Fintype V] in
theorem directed_bound (X : N → V) (d : N → ℝ) (hd : ∀ b, |d b| ≤ 1) (v : V) :
    |directed X d v| ≤ data X v := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
  split
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card N:ℝ)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (hd b)
  · exact abs_zero.le

variable {S : Type*} [Fintype S]

omit [Fintype V] in
theorem unbiased [Nonempty N] (q : S → ℝ) (X : S → N → V) (d : S → N → ℝ)
    (σ : V → ℝ)
    (marg : ∀ b v, (∑ s, q s * (if X s b = v then d s b else 0)) = σ v) (v : V) :
    ∑ s, q s * directed (X s) (d s) v = σ v := by
  unfold directed
  simp only [mul_sum]
  rw [sum_comm]
  have h (b : N) : (∑ s, q s * (if X s b = v then (Fintype.card N:ℝ)⁻¹*d s b else 0)) =
      (Fintype.card N:ℝ)⁻¹ * σ v := by
    rw [← marg b v, mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    split <;> ring
  simp only [h, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel_left₀
    ((Nat.cast_pos.mpr Fintype.card_pos).ne' : (Fintype.card N:ℝ) ≠ 0)]

end Proofs.BeeKEM.Security.SignedAnchor.Payment
