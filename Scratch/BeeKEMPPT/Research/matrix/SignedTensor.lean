import Scratch.BeeKEMPPT.Research.matrix.SignedAverage
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor.Product
open Finset

variable {I : Type*} [DecidableEq I]

theorem telescope (s : Finset I) (x y m : I → ℝ)
    (hx : ∀ i, |x i| ≤ m i) (hy : ∀ i, |y i| ≤ m i) :
    |(∏ i ∈ s, x i) - ∏ i ∈ s, y i| ≤
      ∑ j ∈ s, |x j - y j| * ∏ i ∈ s.erase j, m i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hb : |∏ i ∈ s, x i| ≤ ∏ i ∈ s, m i := by
      rw [abs_prod]
      exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hx i)
    have aux (X Y : ℝ) : x a * X - y a * Y = (x a - y a) * X + y a * (X - Y) := by
      ring
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha, aux]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    · rw [abs_mul]
      refine (mul_le_mul (hy a) ih (abs_nonneg _) ((abs_nonneg _).trans (hy a))).trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have ne : a ≠ j := by rintro rfl; exact ha hj
      rw [erase_insert_of_ne ne, prod_insert (notMem_mono (erase_subset j s) ha)]
      ring

variable [Fintype I] {V : I → Type*} [∀ i, Fintype (V i)]

abbrev Weights (V : I → Type*) := ∀ i, V i → ℝ

def tensor (σ : Weights V) (x : ∀ i, V i) := ∏ i, σ i (x i)

def integral (σ : Weights V) (F : (∀ i, V i) → ℝ) := ∑ x, tensor σ x * F x

def distance (σ τ : Weights V) (i : I) := ∑ v, |σ i v - τ i v|

theorem mixed (D M : Weights V) {c : ℝ} (hM : ∀ i, ∑ v, M i v = c) (j : I) :
    (∑ x : ∀ i, V i, D j (x j) * ∏ i ∈ univ.erase j, M i (x i)) =
      (∑ v, D j v) * c^(Fintype.card I - 1) := by
  let g : Weights V := fun i v ↦ if i = j then D i v else M i v
  have hx (x : ∀ i, V i) :
      D j (x j) * ∏ i ∈ univ.erase j, M i (x i) = ∏ i, g i (x i) := by
    rw [← mul_prod_erase _ _ (mem_univ j)]
    refine congrArg₂ (· * ·) (by simp [g]) (prod_congr rfl fun i hi ↦ ?_)
    simp [g, (mem_erase.mp hi).1]
  simp_rw [hx]
  rw [← Fintype.prod_sum g, ← mul_prod_erase _ _ (mem_univ j)]
  have hh : (∏ i ∈ univ.erase j, ∑ v, g i v) = ∏ _i ∈ univ.erase j, c := by
    refine prod_congr rfl fun i hi ↦ ?_
    simp only [g, ite_eq_right (mem_erase.mp hi).1, hM]
  rw [hh, prod_const, card_erase_of_mem (mem_univ j), card_univ]
  simp [g]

theorem product_distance (σ τ M : Weights V) {c : ℝ}
    (mass : ∀ i, ∑ v, M i v = c)
    (hs : ∀ i v, |σ i v| ≤ M i v) (ht : ∀ i v, |τ i v| ≤ M i v) :
    (∑ x, |tensor σ x - tensor τ x|) ≤
      c^(Fintype.card I-1) * ∑ i, distance σ τ i := by
  refine (sum_le_sum (s := univ) fun x _ ↦ telescope univ
    (fun i ↦ σ i (x i)) (fun i ↦ τ i (x i)) (fun i ↦ M i (x i))
    (fun i ↦ hs i _) (fun i ↦ ht i _)).trans_eq ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mixed (fun i v ↦ |σ i v - τ i v|) M mass j, mul_comm]
  rfl

theorem replace (σ τ M : Weights V) {c : ℝ}
    (mass : ∀ i, ∑ v, M i v = c)
    (hs : ∀ i v, |σ i v| ≤ M i v) (ht : ∀ i v, |τ i v| ≤ M i v)
    (F : (∀ i, V i) → ℝ) (hF : ∀ x, |F x| ≤ 1) :
    |integral σ F - integral τ F| ≤ c^(Fintype.card I-1) * ∑ i, distance σ τ i := by
  rw [integral, integral, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (product_distance σ τ M mass hs ht))
  refine sum_le_sum fun x _ ↦ ?_
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF x)

end Proofs.BeeKEM.Security.SignedAnchor.Product
