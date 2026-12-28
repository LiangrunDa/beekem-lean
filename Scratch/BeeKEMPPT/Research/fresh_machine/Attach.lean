module

public import Scratch.BeeKEMPPT.Research.fresh_machine.SuffixAdvice

@[expose] public section

namespace BeeKEM.GateFlow

open Finset

noncomputable section

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B] [DecidableEq A]

def projectMass (μ : X → ℝ) (g : X → A) (a : A) :=
  ∑ x, if g x = a then μ x else 0

def attachMass (μ : X → ℝ) (g : X → A) (e : A → B → ℝ) (x : X) (b : B) :=
  μ x * (e (g x) b / projectMass μ g (g x))

omit [Fintype A] in
theorem project_nn (μ : X → ℝ) (g : X → A) (nn : ∀ x, 0 ≤ μ x) (a : A) :
    0 ≤ projectMass μ g a :=
  sum_nonneg fun x _ ↦ by split; exact nn x; exact le_rfl

omit [Fintype A] in
theorem atom_le (μ : X → ℝ) (g : X → A) (nn : ∀ x, 0 ≤ μ x) (x : X) :
    μ x ≤ projectMass μ g (g x) := by
  have h := single_le_sum (f := fun y ↦ if g y = g x then μ y else 0)
    (fun i _ ↦ by split; exact nn _; exact le_rfl) (mem_univ x)
  simpa [projectMass] using h

variable (μ : X → ℝ) (g : X → A) (e : A → B → ℝ)

omit [Fintype A] [Fintype B] in
theorem attach_nn (nn : ∀ x, 0 ≤ μ x) (pos : ∀ a b, 0 ≤ e a b) (x : X) (b : B) :
    0 ≤ attachMass μ g e x b :=
  mul_nonneg (nn x) (div_nonneg (pos _ _) (project_nn μ g nn _))

omit [Fintype A] in
theorem attach_left (nn : ∀ x, 0 ≤ μ x)
    (same : ∀ a, ∑ b, e a b = projectMass μ g a) (x : X) :
    ∑ b, attachMass μ g e x b = μ x := by
  by_cases z : projectMass μ g (g x) = 0
  · have eq := le_antisymm ((atom_le μ g nn x).trans_eq z) (nn x)
    simp [attachMass,eq]
  · simp only [attachMass,div_eq_mul_inv,← mul_sum,← sum_mul,same,mul_inv_cancel₀ z,mul_one]

omit [Fintype A] in
theorem attach_right (pos : ∀ a b, 0 ≤ e a b)
    (same : ∀ a, ∑ b, e a b = projectMass μ g a) (a : A) (b : B) :
    projectMass (fun x ↦ attachMass μ g e x b) g a = e a b := by
  have eq : projectMass (fun x ↦ attachMass μ g e x b) g a =
      projectMass μ g a * (e a b / projectMass μ g a) := by
    unfold projectMass
    rw [sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h : g x = a
    · simp [h,attachMass,projectMass]
    · simp [h]
  rw [eq]
  by_cases z : projectMass μ g a = 0
  · have q := single_le_sum (f := e a) (fun j _ ↦ pos _ _) (mem_univ b)
    have f := le_antisymm (q.trans_eq ((same a).trans z)) (pos a b)
    simp [f]
  · exact mul_div_cancel₀ _ z

omit [Fintype A] in
theorem attach_earlier (nn : ∀ x, 0 ≤ μ x)
    (same : ∀ a, ∑ b, e a b = projectMass μ g a) (f : X → ℝ) :
    (∑ z : X × B, attachMass μ g e z.1 z.2 * f z.1) = ∑ x, μ x * f x := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  change (∑ b, attachMass μ g e x b * f x) = _
  rw [← sum_mul,attach_left μ g e nn same]

theorem attach_current (pos : ∀ a b, 0 ≤ e a b)
    (same : ∀ a, ∑ b, e a b = projectMass μ g a) (f : A → B → ℝ) :
    (∑ z : X × B, attachMass μ g e z.1 z.2 * f (g z.1) z.2) =
      ∑ a, ∑ b, e a b * f a b := by
  rw [Fintype.sum_prod_type,sum_comm,sum_comm (s := (univ : Finset A))]
  refine sum_congr rfl fun b _ ↦ ?_
  simp_rw [← attach_right μ g e pos same]
  unfold projectMass
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

end
end BeeKEM.GateFlow
