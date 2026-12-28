import Scratch.BeeKEMPPT.Research.matrix.AffineFeature
import Mathlib.Algebra.Order.BigOperators.Expect

noncomputable section
namespace Proofs.BeeKEM.Security.AffineFeature
open Finset
open scoped BigOperators Classical

variable {I P N C : Type*}

def Covers (t : P → ℝ) (x : ℝ) : Prop :=
  (x ≤ 0 → ∀ p, 0 ≤ t p) ∧ (0 < x → ∃ p, t p = x)

theorem constant_covers [Fintype I] [DecidableEq I] (i₀ : I)
    (u : I → ℝ) (hu : u i₀ = 1) (t : P → ℝ) {x : ℝ}
    (ht : ∀ p, 0 ≤ t p) (listed : 0 < x → ∃ p, t p = x) :
    Covers (fun p ↦ eval (constant i₀ (t p)) u) x := by
  simpa only [constant_eval i₀ _ u hu] using (show Covers t x from ⟨fun _ ↦ ht, listed⟩)

variable [Fintype P]

theorem contribution {x d : ℝ} {t : P → ℝ} (h : Covers t x) (hd : 0 ≤ x+d) :
    0 ≤ polynomial t x * d ∧ (x < 0 → 0 < polynomial t x * d) := by
  by_cases hx : 0 < x
  · obtain ⟨p, hp⟩ := h.2 hx
    have hz : polynomial t x = 0 :=
      prod_eq_zero (mem_univ p) (sub_eq_zero.mpr hp)
    simp [hz, hx.not_gt]
  · have hn := le_of_not_gt hx
    have ht := h.1 hn
    constructor
    · exact mul_nonneg (prod_nonneg fun p _ ↦ sub_nonneg.mpr (hn.trans (ht p))) (by linarith)
    · intro hl
      exact mul_pos (prod_pos fun p _ ↦ sub_pos.mpr (hl.trans_le (ht p))) (by linarith)

structure Batch (N C I P : Type*) where
  l : C → N → I → ℝ
  δ : C → N → I → ℝ
  t : C → N → P → I → ℝ
  w : N → ℝ

namespace Batch
variable [Fintype I] [Fintype N] (A : Batch N C I P)

def Balanced : Prop :=
  ∀ c q, ∑ i, A.w i * coefficient (A.l c i) (A.t c i) (A.δ c i) q = 0

def Honest (u : I → ℝ) : Prop :=
  ∀ c i, 0 < A.w i →
    Covers (fun p ↦ eval (A.t c i p) u) (eval (A.l c i) u) ∧
      0 ≤ eval (A.l c i) u + eval (A.δ c i) u

def Bad (u : I → ℝ) (i : N) : Prop := ∃ c, eval (A.l c i) u < 0

def loss := 𝔼 i, (1 - A.w i)

theorem protected_row (hb : A.Balanced) (hw : ∀ i, 0 ≤ A.w i)
    {u : I → ℝ} (hh : A.Honest u) (i : N) (hi : 0 < A.w i) : ¬ A.Bad u i := by
  rintro ⟨c, hc⟩
  let g := fun j ↦ polynomial (fun p ↦ eval (A.t c j p) u) (eval (A.l c j) u) *
    eval (A.δ c j) u
  have nonneg (j : N) : 0 ≤ A.w j * g j := by
    rcases (hw j).eq_or_lt with he | hp
    · rw [← he, zero_mul]
    · obtain ⟨h₁,h₂⟩ := hh c j hp
      exact mul_nonneg hp.le (contribution h₁ h₂).1
  have eq : ∑ j, A.w j * g j = 0 := weighted _ _ _ _ (hb c) u
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ nonneg j)).mp eq i (mem_univ i)
  obtain ⟨h₁,h₂⟩ := hh c i hi
  exact (mul_pos hi ((contribution h₁ h₂).2 hc)).ne' hz

omit [Fintype P] [Fintype I] in
theorem loss_nonneg (hw : ∀ i, A.w i ≤ 1) : 0 ≤ A.loss :=
  expect_nonneg fun i _ ↦ sub_nonneg.mpr (hw i)

theorem violation_le (hb : A.Balanced) (hw : ∀ i, 0 ≤ A.w i ∧ A.w i ≤ 1)
    {u : I → ℝ} (hh : A.Honest u) :
    (𝔼 i, if A.Bad u i then (1:ℝ) else 0) ≤ A.loss := by
  refine expect_le_expect fun i _ ↦ ?_
  split
  next h =>
    have hn : ¬ 0 < A.w i := fun hi ↦ A.protected_row hb (fun j ↦ (hw j).1) hh i hi h
    linarith [le_of_not_gt hn]
  next => exact sub_nonneg.mpr (hw i).2

end Batch

variable [Fintype I] [Fintype N] [Nonempty N] {Ω : Type*} [Fintype Ω]

theorem transfer (A : Ω → Batch N C I P) (u : Ω → I → ℝ) (B E : Ω → Prop)
    (hw : ∀ z i, 0 ≤ (A z).w i ∧ (A z).w i ≤ 1)
    (good : ∀ z, B z → ¬ E z → (A z).Balanced ∧ (A z).Honest (u z))
    {p : ℝ} (marginal : ∀ i, (𝔼 z, if B z ∧ (A z).Bad (u z) i then (1:ℝ) else 0) = p) :
    p ≤ (𝔼 z, (A z).loss) + (𝔼 z, if E z then (1:ℝ) else 0) := by
  let f : Ω → N → ℝ := fun z i ↦ if B z ∧ (A z).Bad (u z) i then 1 else 0
  have identity : (𝔼 z, 𝔼 i, f z i) = p := by
    rw [expect_comm]
    exact (expect_congr rfl (fun i _ ↦ marginal i)).trans (Fintype.expect_const _)
  rw [← identity, ← expect_add_distrib]
  refine expect_le_expect fun z _ ↦ ?_
  have hn := (A z).loss_nonneg (fun i ↦ (hw z i).2)
  by_cases he : E z
  · rw [ite_eq_left he]
    exact (expect_le univ_nonempty (fun i _ ↦ show f z i ≤ 1 by
      unfold f; split <;> norm_num)).trans (le_add_of_nonneg_left hn)
  rw [ite_eq_right he, add_zero]
  by_cases hb : B z
  · obtain ⟨bal, honest⟩ := good z hb he
    simpa only [f, hb, true_and] using (A z).violation_le bal (hw z) honest
  · simpa [f, hb] using hn

end Proofs.BeeKEM.Security.AffineFeature
