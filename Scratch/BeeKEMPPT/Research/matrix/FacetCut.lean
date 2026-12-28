import Scratch.BeeKEMPPT.Research.matrix.FacetRun
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

namespace Proofs.BeeKEM.Security.Facet
open Finset

def radius (I : Type*) [Fintype I] (B : ℚ) : ℚ := margin I B / (2 * size I B)

variable {I σ : Type*} [Fintype I] {B : ℚ} {o : Oracle I σ} {u : I → ℚ}
    {y : Outcome I σ} {r : Row I}

def value (a : I → ℤ) (x : I → ℝ) : ℝ := ∑ j, (a j : ℝ) * x j

theorem Certified.row (hy : Certified o u B y) (hr : y.reply = some r) (ho : Exact o B) :
    (∀ j, |(r.a j : ℚ)| ≤ B) ∧ 0 < eval r.a y.point - r.b :=
  ho y.prior y.point y.final r (by rw [hy.actual, hr])

theorem Certified.contradiction (hy : Certified o u B y) (hr : y.reply = some r)
    (hB : 1 ≤ B) (hz : r.a = 0) (x : I → ℝ) : ¬ value r.a x ≤ r.b := by
  have hp : 0 < eval r.a u - r.b := (tol_pos I hB _).trans (hy.gap r hr)
  simp only [hz, eval, Pi.zero_apply, Int.cast_zero, zero_mul, sum_const_zero, zero_sub,
    neg_pos] at hp
  simp only [hz, value, Pi.zero_apply, Int.cast_zero, zero_mul, sum_const_zero, not_le]
  exact_mod_cast hp

variable [Nonempty I]

theorem size_pos (I : Type*) [Fintype I] [Nonempty I] (hB : 1 ≤ B) : 0 < size I B :=
  mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (zero_lt_one.trans_le hB)

theorem radius_pos (I : Type*) [Fintype I] [Nonempty I] (hB : 1 ≤ B) : 0 < radius I B :=
  div_pos (tol_pos I hB _) (mul_pos (by norm_num) (size_pos I hB))

theorem Certified.box (hy : Certified o u B y) (hr : y.reply = some r)
    (hB : 1 ≤ B) (ho : Exact o B) {x v : I → ℝ} (hx : value r.a x ≤ r.b)
    (hv : ∀ j, |v j - x j| ≤ (radius I B : ℝ)) :
    value r.a v < (eval r.a u : ℝ) := by
  have ha := (hy.row hr ho).1
  have hm : size I B * radius I B = margin I B / 2 := by
    have hs := size_pos I hB
    rw [radius]
    field_simp
  have hdiff : value r.a v - value r.a x ≤ ((size I B * radius I B : ℚ) : ℝ) := by
    rw [value, value, ← sum_sub_distrib]
    have term (j : I) : (r.a j : ℝ)*v j - (r.a j : ℝ)*x j ≤ (B:ℝ) * radius I B := by
      rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have hb : |(r.a j : ℝ)| ≤ (B:ℝ) := by exact_mod_cast ha j
      exact mul_le_mul hb (hv j) (abs_nonneg _) ((abs_nonneg _).trans hb)
    refine (sum_le_sum fun j _ ↦ term j).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, size]
    push_cast
    ring
  have hm' : margin I B / 2 < eval r.a u - r.b := by
    have ht : 0 < margin I B := tol_pos I hB _
    linarith [hy.gap r hr]
  rw [hm] at hdiff
  have hp : ((margin I B / 2 : ℚ) : ℝ) < (eval r.a u : ℝ) - r.b := by
    exact_mod_cast hm'
  linarith

theorem Certified.ball (hy : Certified o u B y) (hr : y.reply = some r)
    (hB : 1 ≤ B) (ho : Exact o B) {x v : I → ℝ} (hx : value r.a x ≤ r.b)
    (hv : ∑ j, (v j - x j)^2 ≤ (radius I B : ℝ)^2) :
    value r.a v < (eval r.a u : ℝ) := by
  refine hy.box hr hB ho hx fun j ↦ ?_
  have hp : 0 ≤ (radius I B : ℝ) := by exact_mod_cast (radius_pos I hB).le
  rw [← sq_le_sq₀ (abs_nonneg _) hp, sq_abs]
  exact (single_le_sum (f := fun k ↦ (v k - x k)^2) (fun _ _ ↦ sq_nonneg _)
    (mem_univ j)).trans hv

theorem exact_or_cut [LinearOrder I] (hB : 1 ≤ B) (ho : Exact o B)
    (A : σ → (I → ℚ) → Prop) (accept : ∀ s x s', o s x = (s', none) → A s x)
    (u : I → ℚ) (s : σ) :
    ∃ y, run o u B (Fintype.card I + 1) s (Table.initial I) = some y ∧
      Certified o u B y ∧
      ((y.reply = none ∧ A y.prior y.point) ∨
        ∃ r, y.reply = some r ∧ 0 < eval r.a y.point - r.b ∧ margin I B < eval r.a u - r.b ∧
          (r.a = 0 → ∀ x, ¬ value r.a x ≤ r.b) ∧
          ∀ x v, value r.a x ≤ r.b → (∑ j, (v j - x j)^2) ≤ (radius I B : ℝ)^2 →
            value r.a v < (eval r.a u : ℝ)) := by
  obtain ⟨y, hy, hc⟩ := center hB ho u s
  refine ⟨y, hy, hc, ?_⟩
  cases h : y.reply with
  | none =>
    exact Or.inl ⟨rfl, accept _ _ y.final (by rw [hc.actual, h])⟩
  | some r =>
    exact Or.inr ⟨r, rfl, (hc.row h ho).2, hc.gap r h, hc.contradiction h hB,
      fun _ _ hx hv ↦ hc.ball h hB ho hx hv⟩

end Proofs.BeeKEM.Security.Facet
