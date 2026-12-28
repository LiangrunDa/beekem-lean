import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Proofs.BeeKEM.Security.OneComparison

open Finset

theorem step (x p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |x + (p - q)|^3 ≤ |x|^3 + 6 * ((p + q) / 2 * (x + (p - q))^2) := by
  have e := abs_add_le x (p-q)
  have l : |p-q| ≤ p+q := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sq_abs (x + (p-q))]
  set a := |x+(p-q)|
  set b := |x|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  rcases le_total a b with h|h
  · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ ha h 3)
      (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _)))
  · have ab : a-b ≤ p+q := by linarith
    have s : a^2+a*b+b^2 ≤ 3*a^2 := by nlinarith
    have t := mul_le_mul ab s
      (by nlinarith : 0 ≤ a^2+a*b+b^2) (by linarith : 0 ≤ p+q)
    linarith

def gap (p q : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, (p i - q i)

theorem prefix_bound (p q : ℕ → ℝ) (n m : ℕ) (hm : m ≤ n)
    (hp : ∀ i < n, 0 ≤ p i) (hq : ∀ i < n, 0 ≤ q i) :
    |gap p q m|^3 ≤ 6 * ∑ i ∈ range n, ((p i + q i) / 2 * gap p q (i+1)^2) := by
  let f i := (p i + q i) / 2 * gap p q (i+1)^2
  have bd (r : ℕ) (hr : r ≤ n) : |gap p q r|^3 ≤ 6 * ∑ i ∈ range r, f i := by
    induction r with
    | zero => simp [gap]
    | succ r ih =>
      have pr := hp r hr
      have qr := hq r hr
      have eq : gap p q (r+1) = gap p q r + (p r-q r) := sum_range_succ _ _
      rw [sum_range_succ]
      have a := step (gap p q r) (p r) (q r) pr qr
      have b := ih (Nat.le_of_succ_le hr)
      unfold f
      rw [eq]
      linarith
  apply (bd m hm).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum_of_subset_of_nonneg (range_mono hm) ?_
  intro i hi _
  exact mul_nonneg (div_nonneg (add_nonneg (hp i (mem_range.mp hi)) (hq i (mem_range.mp hi)))
    (by norm_num)) (sq_nonneg _)

#print axioms prefix_bound

variable {X : Type} [Fintype X]
def cut (u : X → ℝ) (x y : X) := u x + u y - 2 * u x * u y

private theorem cut_mass (d u : X → ℝ) (hd : ∑ i, d i = 0) :
    (∑ i, d i * ∑ j, d j * cut u i j) = -2*(∑ i, d i * u i)^2 := by
  let s := ∑ i, d i*u i
  have eq (i : X) : (∑ j, d j * cut u i j) = s - 2 * u i * s := by
    calc
      _ = (∑ j, d j)*u i + (∑ j, d j*u j) - 2*u i*(∑ j, d j*u j) := by
        rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        unfold cut
        ring
      _ = _ := by rw [hd,zero_mul,zero_add]
  simp_rw [eq]
  calc
    _ = (∑ i, d i)*s - 2*s*(∑ i, d i * u i) := by
      rw [sum_mul, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hd]; unfold s; ring

def plus (w : Bool × Bool) : ℝ := if w.1 && !w.2 then 1 else 0
def minus (w : Bool × Bool) : ℝ := if w.2 && !w.1 then 1 else 0
def score (w : Bool × Bool) : ℝ := plus w - minus w

theorem energy (d : X → ℝ) (hd : ∑ i, d i = 0) (w : X → Bool × Bool) :
    (∑ i, d i * score (w i))^2 + (∑ i, d i * |score (w i)|)^2 =
      -(∑ i, d i * ∑ j, d j * |score (w i) - score (w j)|) := by
  have eq (i j : X) :
      |score (w i) - score (w j)| =
        cut (plus ∘ w) i j + cut (minus ∘ w) i j := by
    simp only [cut,Function.comp_apply]
    generalize w i = a
    generalize w j = b
    rcases a with ⟨a,b⟩
    rename_i t
    rcases t with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num [score,plus,minus]
  simp only [eq, mul_add, sum_add_distrib]
  rw [cut_mass d _ hd, cut_mass d _ hd]
  have ab (v : Bool × Bool) : |score v| = plus v + minus v := by
    rcases v with ⟨c,d⟩
    cases c <;> cases d <;> norm_num [score,plus,minus]
  simp_rw [ab]
  simp only [Function.comp_apply, score, mul_sub, sum_sub_distrib, mul_add, sum_add_distrib]
  ring

#print axioms energy

def defect (u : X → ℝ) (k : X → X → ℝ) (i j : X) : ℝ :=
  |u j - u i| - (u j - u i) * k i j

omit [Fintype X] in
theorem defect_nonneg (u : X → ℝ) (k : X → X → ℝ) (hk : ∀ i j, |k i j| ≤ 1)
    (i j : X) : 0 ≤ defect u k i j := by
  apply sub_nonneg.mpr
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hk i j)

def pairMass (d c : X → ℝ) (v : X → X → ℝ) :=
  ∑ j, c j * ∑ i, d i * v i j

theorem exchange (d : X → ℝ) (u : X → ℝ) (k : X → X → ℝ)
    (ha : ∀ i j, k j i = -k i j) :
    pairMass d d (fun i j ↦ (u j - u i) * k i j)
       = 2 * ∑ j, d j * u j * ∑ i, d i * k i j := by
  have eq : (∑ j, ∑ i, d j * (d i * (u i * k i j))) =
      -(∑ j, ∑ i, d j * (d i * (u j * k i j))) := by
    rw [sum_comm, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [ha i j]
    ring
  simp only [pairMass, sub_mul, mul_sub, sum_sub_distrib]
  simp only [mul_sum] at *
  rw [eq, sub_neg_eq_add, ← two_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem balance (d : X → ℝ) (hd : ∑ i, d i = 0) (w : X → Bool × Bool)
    (k : X → X → ℝ) (ha : ∀ i j, k j i = -k i j) :
    (∑ i, d i * score (w i))^2 + (∑ i, d i * |score (w i)|)^2 =
      -pairMass d d (defect (score ∘ w) k)
      - 2 * ∑ j, d j * score (w j) * ∑ i, d i * k i j := by
  rw [energy d hd w]
  have split : pairMass d d (defect (score ∘ w) k) =
      (∑ j, d j * ∑ i, d i * |score (w j) - score (w i)|) -
      pairMass d d (fun i j ↦ (score (w j)-score (w i))*k i j) := by
    simp only [pairMass, defect, Function.comp_apply, mul_sub, sum_sub_distrib]
  rw [split, exchange d (fun x ↦ score (w x)) k ha]

  ring

#print axioms balance

theorem cross (p q : X → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hd : ∑ i, (p i-q i) = 0) (w : X → Bool × Bool) (k : X → X → ℝ)
    (ha : ∀ i j, k j i = -k i j) (hk : ∀ i j, |k i j| ≤ 1) :
    (∑ i, (p i - q i) * score (w i))^2 + (∑ i, (p i-q i) * |score (w i)|)^2 ≤
      2 * pairMass p q (defect (score ∘ w) k)
      - 2 * ∑ j, (p j-q j) * score (w j) * ∑ i, (p i-q i) * k i j := by
  let e := defect (score ∘ w) k
  have symm (i j) : e j i = e i j := by
    unfold e defect
    rw [abs_sub_comm, ha i j]
    ring
  have positive (r : X → ℝ) (hr : ∀ i, 0 ≤ r i) : 0 ≤ pairMass r r e :=
    sum_nonneg fun i _ ↦ mul_nonneg (hr i) (sum_nonneg fun j _ ↦
      mul_nonneg (hr j) (defect_nonneg _ _ hk j i))
  have same : pairMass p q e = pairMass q p e := by
    simp only [pairMass, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [symm i j]
    ring
  have expand : pairMass (fun i ↦ p i-q i) (fun i ↦ p i-q i) e =
      (pairMass p p e - pairMass q p e) - (pairMass p q e - pairMass q q e) := by
    simp only [pairMass, sub_mul, mul_sub, sum_sub_distrib]
    ring
  rw [balance (fun i ↦ p i-q i) hd w k ha]
  refine sub_le_sub ?_ le_rfl
  rw [expand,same]
  linarith [positive p hp, positive q hq]

#print axioms cross
end Proofs.BeeKEM.Security.OneComparison
