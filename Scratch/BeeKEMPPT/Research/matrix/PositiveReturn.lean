import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.PositiveReturn

noncomputable section

def race (n : ℕ) (p q : ℝ) : ℝ :=
  ((p - q) ^ 2 / (p + q) * (1 - 1 / (n : ℝ)) + (p + q) / (n : ℝ)) / 2

private theorem frac {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p - q) ^ 2 / (p + q) ≤ |p - q| ∧ |p - q| ≤ p + q := by
  have h : |p - q| ≤ p + q := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨?_, h⟩
  by_cases hs : 0 < p + q
  · rw [div_le_iff₀ hs]
    nlinarith [sq_abs (p - q), mul_le_mul_of_nonneg_left h (abs_nonneg (p - q))]
  · have hz : p + q = 0 := by linarith
    rw [hz, div_zero]
    exact abs_nonneg _

theorem lower {p q : ℝ} (n : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p - q) ^ 2 / (p + q) / 2 ≤ race n p q := by
  have hl := (frac hp hq).1.trans (frac hp hq).2
  have h := div_le_div_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)
  unfold race
  rw [mul_sub, mul_one, mul_one_div]
  linarith

theorem upper {p q : ℝ} {n : ℕ} (hn : 1 ≤ n) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    race n p q ≤ min p q / (n : ℝ) + |p - q| / 2 := by
  have hmin : p + q = 2 * min p q + |p - q| := by
    rcases le_total p q with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (n : ℝ))).mpr (by linarith))
  unfold race
  apply le_trans (div_le_div_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_right (frac hp hq).1 hr) _) (by norm_num))
  rw [hmin]
  apply le_of_eq
  ring

theorem transfer {p q δ : ℝ} (n : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 < δ) :
    |p - q| ≤ δ * (p + q) + race n p q / (2 * δ) := by
  by_cases hs : 0 < p + q
  · have hw : (|p - q| - δ * (p + q)) * (4 * δ) ≤ (p - q) ^ 2 / (p + q) := by
      rw [le_div_iff₀ hs]
      nlinarith [sq_nonneg (|p - q| - 2 * δ * (p + q)), sq_abs (p - q)]
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2 * δ)]
    linarith [lower n hp hq]
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [hp0, hq0, race]

theorem inflate {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y < 1) :
    (1 + x) / (1 - x) * ((1 + y) / (1 - y)) ≤ (1 + (x + y)) / (1 - (x + y)) := by
  have hx' : 0 < 1 - x := by linarith
  have hy' : 0 < 1 - y := by linarith
  have hxy : 0 < 1 - (x + y) := by linarith
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hx hy) (add_nonneg hx hy)]

theorem cutoff {ι : Type} (next : ι → Finset ι) (dist : ι → ℕ) (T : ℕ)
    (u : ι → ℝ) (c : ι → ι → ℝ) (ε : ℝ) (he : 0 ≤ ε) (cap : ∀ v, u v ≤ 1)
    (step : ∀ v, dist v < T → u v ≤ ε + ∑ w ∈ next v, c v w * u w)
    (inc : ∀ v, dist v < T → ∀ w ∈ next v, dist v < dist w)
    (pos : ∀ v, dist v < T → ∀ w ∈ next v, 0 ≤ c v w)
    (cost : ∀ v, dist v < T →
      (∑ w ∈ next v, c v w * (2 : ℝ) ^ dist w) ≤ 7 / 12 * (2 : ℝ) ^ dist v)
    (start : ι) :
    u start ≤ (2 : ℝ) ^ dist start / (2 : ℝ) ^ T + 12 / 5 * ε := by
  have stop (v : ι) (hv : T ≤ dist v) :
      u v ≤ (2 : ℝ) ^ dist v / (2 : ℝ) ^ T + 12 / 5 * ε := by
    apply (cap v).trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ T), one_mul]
    exact pow_le_pow_right₀ (by norm_num) hv
  have go (n : ℕ) : ∀ v, T ≤ dist v + n →
      u v ≤ (2 : ℝ) ^ dist v / (2 : ℝ) ^ T + 12 / 5 * ε := by
    induction n with
    | zero => exact fun v hv ↦ stop v (by simpa using hv)
    | succ n ih =>
      intro v hv
      by_cases hl : dist v < T
      · have hb : (∑ w ∈ next v, c v w) ≤ 7 / 12 := by
          apply le_of_mul_le_mul_right _ (by positivity : 0 < (2 : ℝ) ^ dist v)
          rw [Finset.sum_mul]
          refine le_trans ?_ (cost v hl)
          apply Finset.sum_le_sum
          intro w hw
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (inc v hl w hw).le) (pos v hl w hw)
        calc
          u v ≤ ε + ∑ w ∈ next v, c v w * u w := step v hl
          _ ≤ ε + ∑ w ∈ next v,
                c v w * ((2 : ℝ) ^ dist w / (2 : ℝ) ^ T + 12 / 5 * ε) := by
            apply add_le_add_right
            apply Finset.sum_le_sum
            intro w hw
            have hw' := inc v hl w hw
            exact mul_le_mul_of_nonneg_left (ih w (by omega)) (pos v hl w hw)
          _ = ε + ((∑ w ∈ next v, c v w * (2 : ℝ) ^ dist w) / (2 : ℝ) ^ T +
                (∑ w ∈ next v, c v w) * (12 / 5 * ε)) := by
            simp only [mul_add, div_eq_mul_inv, ← mul_assoc, Finset.sum_add_distrib,
              Finset.sum_mul]
          _ ≤ ε + (7 / 12 * (2 : ℝ) ^ dist v / (2 : ℝ) ^ T +
                7 / 12 * (12 / 5 * ε)) := by
            exact add_le_add_right
              (add_le_add (div_le_div_of_nonneg_right (cost v hl) (by positivity))
                (mul_le_mul_of_nonneg_right hb (by positivity))) _
          _ ≤ (2 : ℝ) ^ dist v / (2 : ℝ) ^ T + 12 / 5 * ε := by
            rw [mul_div_assoc]
            linarith [show 0 ≤ (2 : ℝ) ^ dist v / (2 : ℝ) ^ T by positivity]
      · exact stop v (le_of_not_gt hl)
  exact go T start (by omega)

theorem variational {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (s : ℝ) :
    (p - q) ^ 2 / (p + q) / 2 - (s * (p - q) - s ^ 2 * (p + q) / 2) =
      (p + q) * (s - (p - q) / (p + q)) ^ 2 / 2 := by
  by_cases ht : 0 < p + q
  · field_simp
    ring
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [hp0, hq0]

theorem oneBranch (p q s : ℝ) :
    (2 - s) / 4 * (2 * s) * p + (2 + s) / 4 * (-2 * s) * q =
      s * (p - q) - s ^ 2 * (p + q) / 2 := by
  ring

end

end BeeKEM.Research.PositiveReturn

#print axioms BeeKEM.Research.PositiveReturn.upper
#print axioms BeeKEM.Research.PositiveReturn.transfer
#print axioms BeeKEM.Research.PositiveReturn.inflate
#print axioms BeeKEM.Research.PositiveReturn.cutoff
#print axioms BeeKEM.Research.PositiveReturn.variational
#print axioms BeeKEM.Research.PositiveReturn.oneBranch
