import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Boolean identities used as certificates on complete direction tables. -/

namespace DirectionCertificate

open Finset

abbrev Cube (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def face (f : Cube (n+1) → Bool) (b : Bool) (x : Cube n) : Bool :=
  f (Fin.cons (α := fun _ ↦ Bool) b x)

def diff (f : Cube (n+1) → Bool) (x : Cube n) : Bool :=
  Bool.xor (face f false x) (face f true x)

/-- Degree bound on the multilinear polynomial over the two-element field,
using f(b,x) = f(0,x) + b (f(1,x) + f(0,x)). -/
def Low : (m : ℕ) → (Cube m → Bool) → ℕ → Prop
  | 0, _, _ => True
  | m+1, f, d => Low m (face f false) d ∧
      (face f false = face f true ∨ ∃ k, d = k+1 ∧ Low m (diff f) k)

noncomputable def count (f : Cube n → Bool) : ℝ := ∑ x, if f x then 1 else 0

theorem split (f : Cube (n+1) → Bool) :
    count f = count (face f true) + count (face f false) := by
  let e := Fin.consEquiv (n := n) (fun _ ↦ Bool)
  have he := Fintype.sum_equiv e (fun p ↦ if face f p.1 p.2 then (1 : ℝ) else 0)
    (fun x ↦ if f x then 1 else 0) (fun _ ↦ rfl)
  unfold count
  rw [← he, Fintype.sum_prod_type, Fintype.sum_bool]

theorem diff_count (f : Cube (n+1) → Bool) : count (diff f) ≤ count f := by
  rw [split f]
  unfold count
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  unfold diff
  cases face f false x <;> cases face f true x <;> simp

theorem support (f : Cube n → Bool) (d : ℕ) (hl : Low n f d)
    (hn : ∃ x, f x = true) : (2:ℝ)^n ≤ 2^d * count f := by
  induction n generalizing d with
  | zero =>
    rcases hn with ⟨x, hx⟩
    have h : 1 ≤ count f := by
      have hx' : (1:ℝ) = if f x then 1 else 0 := by simp [hx]
      rw [hx']
      exact single_le_sum (f := fun y ↦ if f y then (1:ℝ) else 0)
        (fun y _ ↦ by split <;> simp) (mem_univ x)
    rw [pow_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h
  | succ n ih =>
    rw [Low] at hl
    by_cases h : face f false = face f true
    · rcases hn with ⟨x, hx⟩
      have hx' : face f (x 0) (Fin.tail x) = true := by
        simpa only [face, Fin.cons_self_tail] using hx
      have hf : face f false (Fin.tail x) = true := by
        cases hb : x 0
        · rwa [hb] at hx'
        · rw [h]
          rwa [hb] at hx'
      have he := ih (face f false) d hl.1 ⟨_, hf⟩
      rw [split f, ← h, pow_succ, mul_add]
      linarith
    · obtain ⟨k, rfl, hk⟩ := hl.2.resolve_left h
      obtain ⟨x, hx⟩ := Function.ne_iff.mp h
      have hf : diff f x = true := by
        unfold diff
        revert hx
        cases face f false x <;> cases face f true x <;> simp
      have he := ih (diff f) k hk ⟨x, hf⟩
      have hb := mul_le_mul_of_nonneg_left (diff_count f) (show 0 ≤ (2:ℝ)^k by positivity)
      rw [pow_succ, pow_succ]
      linarith

/-- After freezing the base, independent new tables remove the cost of
conditioning on an exceptional subset of bases. -/
theorem repeat_bound (p q ρ : ℝ) (R : ℕ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hQ : q ≤ 1) (hr : ρ ≤ 1)
    (h : p ≤ 1 - ρ * (1 - q)) :
    p^R ≤ q + (1-q) * (1-ρ)^R := by
  have hcv := (convexOn_pow (𝕜 := ℝ) R).2 (x := 1) (y := 1-ρ)
    (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (sub_nonneg.mpr hr))
    hq (sub_nonneg.mpr hQ) (by ring)
  simp only [smul_eq_mul, mul_one, one_pow] at hcv
  exact (pow_le_pow_left₀ hp (show p ≤ q + (1-q)*(1-ρ) by linarith) R).trans hcv

theorem density (f : Cube n → Bool) (d : ℕ) (hl : Low n f d)
    (hn : ∃ x, f x = true) :
    1 / (2:ℝ)^d ≤ count f / 2^n := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact support f d hl hn

/-- An arbitrary public selection procedure can issue a different identity
for each table. It must give a nonzero identity on every rejected table. -/
theorem certificate {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (keep : Y → Bool) (F : Y → Cube n → Bool) (d R : ℕ)
    (hμ : ∀ y, 0 ≤ μ y) (hs : ∑ y, μ y = 1)
    (hl : ∀ y, keep y = false → Low n (F y) d)
    (hn : ∀ y, keep y = false → ∃ x, F y x = true) :
    let q := ∑ y, μ y * (if keep y then (1:ℝ) else 0)
    (∑ y, μ y * (1 - count (F y) / 2^n)) ^ R ≤
      q + (1 - q) * (1 - 1 / (2:ℝ)^d)^R := by
  let w (y : Y) := if keep y then (1:ℝ) else 0
  have hw (y : Y) : 0 ≤ w y ∧ w y ≤ 1 := by unfold w; split <;> simp
  have hb (y : Y) : count (F y) ≤ 2 ^ n := by
    calc
      _ ≤ ∑ _ : Cube n, (1:ℝ) := sum_le_sum fun x _ ↦ by split <;> simp
      _ = _ := by simp [Cube]
  refine repeat_bound _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · exact sum_nonneg fun y _ ↦ mul_nonneg (hμ y)
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (hb y)))
  · exact sum_nonneg fun y _ ↦ mul_nonneg (hμ y) (hw y).1
  · refine le_trans ?_ hs.le
    exact sum_le_sum fun y _ ↦ mul_le_of_le_one_right (hμ y) (hw y).2
  · exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  · calc
      _ ≤ ∑ y, μ y * (1 - 1 / (2:ℝ)^d * (1 - w y)) := by
        apply sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (hμ y)
        apply sub_le_sub_left
        unfold w
        cases hk : keep y
        · simpa only [Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one] using
            density (F y) d (hl y hk) (hn y hk)
        · simp only [↓reduceIte, sub_self, mul_zero]
          exact div_nonneg (sum_nonneg fun x _ ↦ by split <;> simp) (by positivity)
      _ = _ := by
        simp only [w, mul_sub, mul_one, sum_sub_distrib, hs, mul_sum]
        congr 1
        rw [← sum_mul, hs, one_mul]
        congr 1
        apply sum_congr rfl
        intro y _
        ring

end DirectionCertificate
