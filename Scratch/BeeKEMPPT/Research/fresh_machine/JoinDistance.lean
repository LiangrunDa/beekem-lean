module

public import Scratch.BeeKEMPPT.Research.fresh_machine.MovingCode
public import Scratch.BeeKEMPPT.Research.fresh_machine.AnchorSmooth

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real Function

noncomputable section

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B] [DecidableEq A]

def massGap (p q : X → ℝ) := ∑ x, |p x-q x|

theorem mean_gap (p q : X → ℝ) (f : X → ℝ) (unit : ∀ x, |f x| ≤ 1) :
    |meanOf p f - meanOf q f| ≤ massGap p q := by
  unfold meanOf massGap
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (unit x)

theorem row_cancel {p : B → ℝ} (pos : ∀ b, 0 ≤ p b) {a : ℝ} (sum : ∑ b, p b = a)
    (b : B) : a*(p b/a)=p b := by
  by_cases h : a = 0
  · have z := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ pos j)).mp (sum.trans h) b (mem_univ _)
    simp [h,z]
  · exact mul_div_cancel₀ _ h

theorem subprob {p : B → ℝ} {a : ℝ} (sum : ∑ b, p b = a) :
    (∑ b, p b/a) ≤ 1 := by
  simp only [div_eq_mul_inv,← sum_mul,sum]
  by_cases h : a = 0
  · simp [h]
  · exact le_of_eq (mul_inv_cancel₀ h)

theorem gap_row {p q : B → ℝ} (pos : ∀ b, 0 ≤ p b) (nn : ∀ b, 0 ≤ q b)
    {x y : ℝ} (sp : ∑ b, p b = x) (sq : ∑ b, q b = y) :
    x*(∑ b, |p b/x-q b/y|) ≤ 2*massGap p q := by
  have xp : 0 ≤ x := (sum_nonneg (fun i _ ↦ pos i)).trans_eq sp
  have yp : 0 ≤ y := (sum_nonneg (fun i _ ↦ nn i)).trans_eq sq
  have t (b : B) (_ : b ∈ univ) :
      x*|p b/x-q b/y| ≤ |p b-q b| + |x-y| *(q b/y) := by
    rw [← abs_of_nonneg xp,← abs_mul,abs_of_nonneg xp,mul_sub,row_cancel pos sp]
    have a := abs_sub_le (p b) (q b) (x*(q b/y))
    have u : q b-x*(q b/y) = (y-x)*(q b/y) := by rw [sub_mul,row_cancel nn sq]
    rwa [u,abs_mul,abs_sub_comm y x,abs_of_nonneg (div_nonneg (nn b) yp)] at a
  have z := sum_le_sum t
  rw [← mul_sum,sum_add_distrib,← mul_sum] at z
  have a : |x-y| ≤ massGap p q := by
    rw [← sp,← sq,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have b := mul_le_of_le_one_right (abs_nonneg (x-y)) (subprob sq)
  unfold massGap at *
  linarith

theorem change_left {p q : B → ℝ} (nn : ∀ b, 0 ≤ q b) {a x y : ℝ} (pos : 0 ≤ a)
    (sq : ∑ b, q b = y) (v : ℝ) :
    (∑ b, |a*(p b/x)-v*(q b/y)|) ≤ |a-v| + a*(∑ b, |p b/x-q b/y|) := by
  have yp : 0 ≤ y := (sum_nonneg (fun i _ ↦ nn i)).trans_eq sq
  have t (b : B) (_ : b ∈ univ) :
      |a*(p b/x)-v*(q b/y)| ≤ a*|p b/x-q b/y| + |a-v| *(q b/y) := by
    have h := abs_sub_le (a*(p b/x)) (a*(q b/y)) (v*(q b/y))
    rwa [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg pos,
      abs_of_nonneg (div_nonneg (nn b) yp)] at h
  have z := sum_le_sum t
  rw [sum_add_distrib,← mul_sum,← mul_sum] at z
  linarith [mul_le_of_le_one_right (abs_nonneg (a-v)) (subprob sq)]

def extendMass (μ : X → ℝ) (g : X → A) (e : A → B → ℝ) (z : X × B) :=
  attachMass μ g e z.1 z.2

theorem attach_gap {μ ν : X → ℝ} {g : X → A} {e f : A → B → ℝ}
    (nn : ∀ x, 0 ≤ μ x)
    (he : ∀ a b, 0 ≤ e a b) (hf : ∀ a b, 0 ≤ f a b)
    (left : ∀ a, ∑ b, e a b = projectMass μ g a)
    (right : ∀ a, ∑ b, f a b = projectMass ν g a) :
    massGap (extendMass μ g e) (extendMass ν g f) ≤
      massGap μ ν + 2*(∑ a, massGap (e a) (f a)) := by
  let costOn := fun a ↦ ∑ b, |e a b/projectMass μ g a-f a b/projectMass ν g a|
  have step : massGap (extendMass μ g e) (extendMass ν g f) ≤
      massGap μ ν + meanOf μ (costOn ∘ g) := by
    rw [massGap,Fintype.sum_prod_type,massGap,meanOf,← sum_add_distrib]
    exact sum_le_sum fun x _ ↦ change_left (p := e (g x)) (x := projectMass μ g (g x))
      (hf (g x)) (nn x) (right (g x)) (ν x)
  rw [mean_project] at step
  refine step.trans (add_le_add le_rfl ?_)
  rw [mul_sum]
  exact sum_le_sum fun a _ ↦ gap_row (he a) (hf a) (left a) (right a)

end
end BeeKEM.GateFlow
