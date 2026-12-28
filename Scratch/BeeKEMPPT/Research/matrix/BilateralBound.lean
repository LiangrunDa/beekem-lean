import Scratch.BeeKEMPPT.Research.matrix.BilateralRisk
import Scratch.BeeKEMPPT.Research.matrix.JointConcentration

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Bilateral
open Finset
open scoped BigOperators

def rate (b n : ℕ) := Real.sqrt (32*((b:ℝ)+1)/n) / 2

section generalize
variable {X C : Type} [Fintype X] (g : C → X → ℝ)

def Covered (b : ℕ) : Prop :=
  ∃ menu : Fin (2^b) → C, ∀ (n : ℕ) [NeZero n] (z : Fin n → X) (c : C),
    ∃ i, (𝔼 x, g c x) - (𝔼 j, g c (z j)) ≤
      (𝔼 x, g (menu i) x) - (𝔼 j, g (menu i) (z j))

theorem generalize [Nonempty X] {b : ℕ} (range : ∀ c x, g c x ∈ Set.Icc 0 2)
    (cover : Covered g b) (n : ℕ) [NeZero n] : Uniform g n (rate b n) := by
  obtain ⟨menu, cmp⟩ := cover
  intro choose
  choose pick good using fun z ↦ cmp n z (choose z)
  let v := fun i x ↦ 2 * g (menu i) x - 1
  have hv : ∀ i x, v i x ∈ Set.Icc (-1) 3 := by
    intro i x
    obtain ⟨hl,hu⟩ := range (menu i) x
    constructor <;> unfold v <;> linarith
  have bound := Joint.tune (Nat.cast_pos.mpr (NeZero.pos n)) (Nat.cast_nonneg (α := ℝ) b)
    (Joint.log_size (I := Fin (2^b)) b (le_of_eq (Fintype.card_fin _)))
    (Joint.Symmetry.uniform_bound v pick hv)
  rw [← sub_le_iff_le_add', ← expect_sub_distrib, rate, le_div_iff₀' (by norm_num)]
  rw [mul_expect]
  refine le_trans (expect_le_expect fun z _ ↦ ?_) bound
  simp only [v, Joint.empirical, expect_sub_distrib, Fintype.expect_const, ← mul_expect]
  linarith [good z]

end generalize

theorem cap_extra {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    min 2 ((1+d)*x) ≤ min 2 x + 2*d := by
  rcases le_total x 2 with h | h
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by nlinarith)
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))

variable {H U V : Type} {A : U → Type} {B : V → Type} {k K J : ℕ}
    [Fintype U] [Nonempty U] [Fintype V] [Nonempty V] [NeZero K] [NeZero J]
    [Nonempty H] [∀ u, Nonempty (A u)] [∀ v, Nonempty (B v)]
    (w : Fin k → ℝ) (W : Fee H A B)
    (fit : ∀ L : Fin K → U, (Fin J → Fin k → V) → Left H A L)
    (p : (Fin K → U) → (Fin J → Fin k → V) → ∀ v, B v)

theorem finite_bound (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (best : ∀ L R, Optimal w W L R (fit L R))
    (reply : ∀ L R, Replies W L (fit L R) (p L R))
    {b₁ b₂ : ℕ}
    (left : ∀ T, Covered (checkLeft w W T) b₁)
    (right : ∀ L : Fin K → U, Covered (checkRight w W L) b₂) :
    validation w W fit p ≤ min 2 ((∑ j, w j) * population W) + rate b₁ K + rate b₂ J :=
  validation_bound w W fit p hw good best reply
    (fun T ↦ generalize _ (checkLeft_range w W hw good T) (left T) K)
    (fun L ↦ generalize _ (checkRight_range w W hw good L) (right L) J)

theorem normalized_bound (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (best : ∀ L R, Optimal w W L R (fit L R))
    (reply : ∀ L R, Replies W L (fit L R) (p L R))
    {b₁ b₂ : ℕ}
    (left : ∀ T, Covered (checkLeft w W T) b₁)
    (right : ∀ L : Fin K → U, Covered (checkRight w W L) b₂)
    {d : ℝ} (hd : 0 ≤ d) (mass : ∑ j, w j = 1+d) :
    validation w W fit p ≤ min 2 (population W) + 2*d + rate b₁ K + rate b₂ J := by
  refine (finite_bound w W fit p hw good best reply left right).trans ?_
  rw [mass]
  exact add_le_add (add_le_add (cap_extra hd _) le_rfl) le_rfl

def samples (b t : ℕ) := 8*(b+1)*(t+1)^2

theorem rate_le {b n t : ℕ} (budget : samples b t ≤ n) :
    rate b n ≤ 1 / ((t:ℝ)+1) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by unfold samples; positivity) budget)
  have h : 8*((b:ℝ)+1)*((t:ℝ)+1)^2 ≤ n := by
    unfold samples at budget
    exact_mod_cast budget
  rw [rate, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  field_simp
  linarith

theorem sequential (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (b₁ : ℕ) (left : ∀ T, Covered (checkLeft w W T) b₁)
    (b₂ : ℕ → ℕ) (right : ∀ m [NeZero m] (L : Fin m → U), Covered (checkRight w W L) (b₂ m))
    (t : ℕ) (m : ℕ) [NeZero m] (leftSize : samples b₁ t ≤ m)
    (n : ℕ) [NeZero n] (rightSize : samples (b₂ m) t ≤ n)
    (plan : ∀ L : Fin m → U, (Fin n → Fin k → V) → Left H A L)
    (answer : (Fin m → U) → (Fin n → Fin k → V) → ∀ v, B v)
    (best : ∀ L R, Optimal w W L R (plan L R))
    (reply : ∀ L R, Replies W L (plan L R) (answer L R))
    {d : ℝ} (hd : 0 ≤ d) (mass : ∑ j, w j = 1+d) :
    validation w W plan answer ≤ min 2 (population W) + 2*d + 2/((t:ℝ)+1) := by
  refine (normalized_bound w W plan answer hw good best reply left (right m) hd mass).trans ?_
  rw [add_assoc (min _ _ + 2*d)]
  refine add_le_add le_rfl ?_
  exact (add_le_add (rate_le leftSize) (rate_le rightSize)).trans_eq (by ring)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Bilateral
