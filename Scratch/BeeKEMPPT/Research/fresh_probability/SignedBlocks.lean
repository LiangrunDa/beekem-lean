import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.FreshProbability.SignedBlocks

open scoped BigOperators
noncomputable section

variable {I Ω Y : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype Y]

def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def run (p : I → ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ x : I → Bool, (∏ i, bern (p i) (x i)) * f x

def valid {A : Type} (p : A → ℝ) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ 1

theorem run_valid (p : I → ℝ) (f : (I → Bool) → ℝ)
    (hp : valid p) (hf : valid f) : 0 ≤ run p f ∧ run p f ≤ 1 := by
  have hn (x : I → Bool) : 0 ≤ ∏ i, bern (p i) (x i) := by
    apply Finset.prod_nonneg
    intro i _
    unfold bern
    split
    · exact (hp i).1
    · exact sub_nonneg.mpr (hp i).2
  have ht : (∑ x : I → Bool, ∏ i, bern (p i) (x i)) = 1 := by
    rw [← Fintype.prod_sum (fun i b ↦ bern (p i) b)]
    simp [bern]
  constructor
  · exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hn x) (hf x).1
  · unfold run
    conv_rhs => rw [← ht]
    exact Finset.sum_le_sum fun x _ ↦ mul_le_of_le_one_right (hn x) (hf x).2

def slope (p : I → ℝ) (f : (I → Bool) → ℝ) (i : I) : ℝ :=
  run (Function.update p i 1) f - run (Function.update p i 0) f

theorem slope_le (p : I → ℝ) (f : (I → Bool) → ℝ) (i : I)
    (hp : valid p) (hf : valid f) : |slope p f i| ≤ 1 := by
  have hv (b : ℝ) (hb : 0 ≤ b ∧ b ≤ 1) : valid (Function.update p i b) := by
    intro j
    by_cases h : j = i
    · subst j
      simpa using hb
    · simpa [Function.update_of_ne h] using hp j
  have h1 := run_valid _ f (hv 1 ⟨zero_le_one, le_rfl⟩) hf
  have h0 := run_valid _ f (hv 0 ⟨le_rfl, zero_le_one⟩) hf
  unfold slope
  rw [abs_le]
  constructor <;> linarith

theorem slope_eq (p q : I → ℝ) (f : (I → Bool) → ℝ) (i : I)
    (h : ∀ j, j ≠ i → q j = p j) : slope q f i = slope p f i := by
  have he (b : ℝ) : Function.update q i b = Function.update p i b := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simpa [Function.update_of_ne hj] using h j hj
  simp only [slope, he]

theorem run_sub (p q : I → ℝ) (f : (I → Bool) → ℝ) (i : I)
    (h : ∀ j, j ≠ i → q j = p j) :
    run q f - run p f = (q i - p i) * slope p f i := by
  unfold slope run
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have he (r : I → ℝ) (hr : ∀ j, j ≠ i → r j = p j) :
      (∏ j, bern (r j) (x j)) =
        bern (r i) (x i) * ∏ j ∈ Finset.univ.erase i, bern (p j) (x j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [hr j (Finset.mem_erase.mp hj).1]
  have hu (b : ℝ) (j : I) (hj : j ≠ i) :
      Function.update p i b j = p j := Function.update_of_ne hj _ _
  rw [he q h, he p (fun _ _ ↦ rfl), he _ (hu 1), he _ (hu 0)]
  simp only [Function.update_self]
  cases hx : x i <;> simp [bern] <;> ring

theorem step (p q : Ω → I → ℝ) (f : Ω → (I → Bool) → ℝ)
    (i : I) (refresh : Ω → Y → Ω)
    (preserve : ∀ g : Ω → ℝ, (𝔼 x, 𝔼 y, g (refresh x y)) = 𝔼 x, g x)
    (hp : ∀ x, valid (p x)) (hf : ∀ x, valid (f x))
    (one : ∀ x j, j ≠ i → q x j = p x j)
    (hidden : ∀ x y j, j ≠ i → p (refresh x y) j = p x j)
    (base : ∀ x y, f (refresh x y) = f x) :
    |(𝔼 x, run (q x) (f x)) - 𝔼 x, run (p x) (f x)| ≤
        𝔼 x, |𝔼 y, (q (refresh x y) i - p (refresh x y) i)| := by
  rw [← Finset.expect_sub_distrib, ← preserve]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun x _ ↦ ?_)
  have hs (y : Y) : run (q (refresh x y)) (f (refresh x y)) -
      run (p (refresh x y)) (f (refresh x y)) =
      (q (refresh x y) i - p (refresh x y) i) * slope (p x) (f x) i := by
    rw [run_sub _ _ _ i (one _), base, slope_eq _ _ _ _ (hidden x y)]
  simp only [hs, ← Finset.expect_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (slope_le _ _ _ (hp x) (hf x))

theorem batch (t : ℕ) (p : ℕ → Ω → I → ℝ) (f : Ω → (I → Bool) → ℝ)
    (i : ℕ → I) (refresh : ℕ → Ω → Y → Ω)
    (preserve : ∀ k < t, ∀ g : Ω → ℝ, (𝔼 x, 𝔼 y, g (refresh k x y)) = 𝔼 x, g x)
    (hp : ∀ k < t, ∀ x, valid (p k x)) (hf : ∀ x, valid (f x))
    (one : ∀ k < t, ∀ x j, j ≠ i k → p (k+1) x j = p k x j)
    (hidden : ∀ k < t, ∀ x y j, j ≠ i k → p k (refresh k x y) j = p k x j)
    (base : ∀ k < t, ∀ x y, f (refresh k x y) = f x) :
    |(𝔼 x, run (p t x) (f x)) - 𝔼 x, run (p 0 x) (f x)| ≤
        ∑ k ∈ Finset.range t,
          𝔼 x, |𝔼 y, (p (k+1) (refresh k x y) (i k) - p k (refresh k x y) (i k))| := by
  let a (k : ℕ) := 𝔼 x, run (p k x) (f x)
  change |a t - a 0| ≤ _
  rw [← Finset.sum_range_sub a t]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have h := Finset.mem_range.mp hk
  exact step (p k) (p (k+1)) f (i k) (refresh k) (preserve k h) (hp k h) hf
    (one k h) (hidden k h) (base k h)

theorem splice_preserve {J : Type} [Fintype J] [DecidableEq J]
    {A : J → Type} [∀ j, Fintype (A j)] [Nonempty (∀ j, A j)]
    (keep : J → Bool) (g : (∀ j, A j) → ℝ) :
    (𝔼 x : ∀ j, A j, 𝔼 y : ∀ j, A j, g (fun j ↦ if keep j then x j else y j)) =
      𝔼 x, g x := by
  let swap : ((∀ j, A j) × (∀ j, A j)) → ((∀ j, A j) × (∀ j, A j)) :=
    fun z ↦ (fun j ↦ if keep j then z.1 j else z.2 j,
             fun j ↦ if keep j then z.2 j else z.1 j)
  have inv : Function.Involutive swap := by
    intro z
    apply Prod.ext <;> funext j <;> cases h : keep j <;> simp [swap, h]
  have e := Fintype.expect_equiv (show _ ≃ _ from ⟨swap,swap,inv,inv⟩)
    (fun z ↦ g (swap z).1) (fun z ↦ g z.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product,
      Finset.expect_product] at e
  simpa only [Fintype.expect_const] using e

def corner (a b h hx hy g gx gy : ℝ) : ℝ :=
  (a - (h - hx)) * (b - (g - gy)) - (h - hy) * (g - gx)

theorem four_corners (a₀ a₁ b₀ b₁ u v w r x y z s : ℝ) :
    corner a₀ b₀ u v w x y z + corner a₁ b₀ v u r y x s +
      corner a₀ b₁ w r u z s x + corner a₁ b₁ r w v s z y =
    (a₀ + a₁) * (b₀ + b₁) := by
  unfold corner
  ring

def area (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

def twoOrders (a b h hx hy hxy : ℝ × ℝ) : ℝ :=
  area (a + hx - h) (b + hxy - hx) + area (a + hxy - hy) (b + hy - h)

theorem twoPaths (a₀ a₁ b₀ b₁ u v w r : ℝ × ℝ) :
    twoOrders a₀ b₀ u v w r + twoOrders a₁ b₀ v u r w +
      twoOrders a₀ b₁ w r u v + twoOrders a₁ b₁ r w v u =
    2 * area (a₀ + a₁) (b₀ + b₁) := by
  simp only [twoOrders, area, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  ring

theorem area_change (a b c d s u v : ℝ) :
    area (a,c) (b,d) - area (a-u,c-v) (b-s*u,d-s*v) =
      u * (d - s*c) + v * (s*a - b) := by
  unfold area
  ring

end
end BeeKEM.Research.FreshProbability.SignedBlocks

#print axioms BeeKEM.Research.FreshProbability.SignedBlocks.batch
#print axioms BeeKEM.Research.FreshProbability.SignedBlocks.splice_preserve
#print axioms BeeKEM.Research.FreshProbability.SignedBlocks.four_corners
#print axioms BeeKEM.Research.FreshProbability.SignedBlocks.twoPaths
#print axioms BeeKEM.Research.FreshProbability.SignedBlocks.area_change
