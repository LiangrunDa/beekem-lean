import Scratch.BeeKEMPPT.Research.matrix.PrefixJoint

noncomputable section
namespace Proofs.BeeKEM.Security.MultiView
open Finset Cslib
open scoped BigOperators NNReal

section fixed

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def hit (a : Z → ℕ) (r : X → ℕ) (k : ℕ) : ℝ :=
  𝔼 z, 𝔼 x, if a z / 2^k = r x / 2^k then (1:ℝ) else 0

def miss (a : Z → ℕ) (s : Y → ℕ) (k : ℕ) : ℝ :=
  𝔼 z, 𝔼 y, if a z / 2^k = s y / 2^k then (0:ℝ) else 1

def accept (a : Z → ℕ) (r : X → ℕ) (s : Y → ℕ) (k : ℕ) :=
  (hit a r k + miss a s k) / 2

theorem hit_dot {a : Z → ℕ} (r : X → ℕ) {b k : ℕ}
    (ha : ∀ z, a z < 2^b) (hk : k ≤ b) :
    hit a r k = ∑ u ∈ range (2^(b-k)), mass a k u * mass r k u := by
  unfold hit mass
  simp_rw [Fintype.expect_mul_expect, ← expect_sum_comm]
  refine expect_congr rfl fun z _ ↦ expect_congr rfl fun x _ ↦ ?_
  have h := mem_range.mpr (prefix_lt ha hk z)
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, ite_eq_left h]
  simp only [eq_comm]

theorem miss_eq [Nonempty Z] [Nonempty Y] (a : Z → ℕ) (s : Y → ℕ) (k : ℕ) :
    miss a s k = 1 - hit a s k := by
  rw [eq_sub_iff_add_eq, miss, hit, ← expect_add_distrib, ← Fintype.expect_const (ι := Z) (1:ℝ)]
  refine expect_congr rfl fun z _ ↦ ?_
  rw [← expect_add_distrib, ← Fintype.expect_const (ι := Y) (1:ℝ)]
  refine expect_congr rfl fun y _ ↦ ?_
  split <;> simp

theorem level_exact [Nonempty X] [Nonempty Y] {r : X → ℕ} {s : Y → ℕ} {b k : ℕ}
    (hr : ∀ x, r x < 2^b) (hs : ∀ y, s y < 2^b) (hk : k ≤ b) :
    level r s b k = 2 * (accept r r s k - accept s r s k) := by
  rw [accept, accept, miss_eq, miss_eq,
    hit_dot _ hr hk, hit_dot _ hr hk, hit_dot _ hs hk, hit_dot _ hs hk]
  let dot := fun (m n : ℕ → ℝ) ↦ ∑ u ∈ range (2^(b-k)), m u * n u
  let p := mass r k
  let q := mass s k
  calc
    level r s b k = (dot p p - dot p q) - (dot q p - dot q q) := by
      simp only [level, dot, p, q, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      ring
    _ = _ := by unfold dot p q; ring

end fixed

section outer

variable {J : ℕ} {Θ : Fin J → Type} {X Y : ∀ j, Θ j → Type}
    [∀ j, Fintype (Θ j)] [∀ j θ, Fintype (X j θ)] [∀ j θ, Fintype (Y j θ)]
    (r : ∀ j θ, X j θ → ℕ) (s : ∀ j θ, Y j θ → ℕ)

def advantage (b : ℕ) :=
  𝔼 j, 𝔼 k ∈ range b, 𝔼 θ,
    (accept (r j θ) (r j θ) (s j θ) k - accept (s j θ) (r j θ) (s j θ) k)

theorem budget_exact [∀ j θ, Nonempty (X j θ)] [∀ j θ, Nonempty (Y j θ)] {b : ℕ}
    (hr : ∀ j θ x, r j θ x < 2^b) (hs : ∀ j θ y, s j θ y < 2^b) :
    budget r s b = 2 * ((J:ℝ) * ((b:ℝ) * advantage r s b)) := by
  have hJ (f : Fin J → ℝ) : (J:ℝ) * (𝔼 j, f j) = ∑ j, f j := by
    simpa only [Fintype.card_fin] using Fintype.card_mul_expect f
  have hb (f : ℕ → ℝ) : (b:ℝ) * (𝔼 k ∈ range b, f k) = ∑ k ∈ range b, f k := by
    simpa only [card_range] using card_mul_expect (range b) f
  unfold budget energy advantage
  rw [mul_expect, hJ, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hb, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mul_expect]
  exact expect_congr rfl fun θ _ ↦ level_exact (hr j θ) (hs j θ) (mem_range.mp hk).le

end outer

theorem budget_negligible {J b P : ℕ → ℕ} {a : ℕ → ℝ}
    {Θ : ∀ z, Fin (J z) → Type} {X Y : ∀ z j, Θ z j → Type}
    [∀ z j, Fintype (Θ z j)] [∀ z j θ, Fintype (X z j θ)] [∀ z j θ, Fintype (Y z j θ)]
    [∀ z j θ, Nonempty (X z j θ)] [∀ z j θ, Nonempty (Y z j θ)]
    (r : ∀ z j θ, X z j θ → ℕ) (s : ∀ z j θ, Y z j θ → ℕ)
    (hr : ∀ z j θ x, r z j θ x < 2^(b z)) (hs : ∀ z j θ y, s z j θ y < 2^(b z))
    (hp : PolynomiallyBounded P) (small : Crypto.Negligible (fun z ↦ ‖a z‖₊))
    (scale : ∀ z, (P z:ℝ) * a z = (J z:ℝ) * ((b z:ℝ) * advantage (r z) (s z) (b z))) :
    Crypto.Negligible (fun z ↦ ‖budget (r z) (s z) (b z)‖₊) := by
  have hc : PolynomiallyBounded (fun _ ↦ 2) := by fun_prop
  refine Crypto.negligible_of_le ((small.polynomiallyBounded_mul hp).polynomiallyBounded_mul hc)
    fun z ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mul,
    NNReal.coe_natCast, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs,
    budget_exact _ _ (hr z) (hs z), ← scale z, abs_mul, abs_mul]
  simp

end Proofs.BeeKEM.Security.MultiView
