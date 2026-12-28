module

public import Scratch.BeeKEMPPT.Research.fresh_machine.JoinDistance

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real Function

noncomputable section

variable {W D X A B : Type} [Fintype X] [Fintype A] [Fintype B] [DecidableEq A]

def Draws (data : W → D → ℝ) (S : W → Prop) (μ : W → X → ℝ) (h : ℕ) : Prop :=
  (∀ w, S w → Dist (μ w)) ∧
  ∀ w, S w → ∀ z, S z → ∀ δ : ℝ, 0 ≤ δ →
   (∀ d, |data w d-data z d| ≤ δ) → massGap (μ w) (μ z) ≤ 2*h*δ

theorem independent_draw (data : W → D → ℝ) (S : W → Prop) {p : X → ℝ} (hp : Dist p) :
    Draws data S (fun _ ↦ p) 0 := by
  refine ⟨fun _ _ ↦ hp,?_⟩
  intro w _ z _ δ _ _
  simp [massGap]

theorem root_draw {data : W → D → ℝ} {S : W → Prop} {μ : W → X → ℝ}
    (law : ∀ w, S w → Dist (μ w)) (index : X → D)
    (mark : ∀ w, S w → ∀ x, μ w x = data w (index x)) :
    Draws data S μ (Fintype.card X) := by
  refine ⟨law,?_⟩
  intro w hw z hz δ hd near
  have e := sum_le_sum (s := univ) (fun x _ ↦ near (index x))
  simp only [sum_const,card_univ,nsmul_eq_mul,← mark w hw,← mark z hz] at e
  unfold massGap
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card X)) hd]

omit [Fintype A] in
theorem extend_dist {μ : X → ℝ} {g : X → A} {e : A → B → ℝ}
    (law : Dist μ) (nn : ∀ a b, 0 ≤ e a b)
    (same : ∀ a, ∑ b, e a b = projectMass μ g a) : Dist (extendMass μ g e) := by
  refine ⟨fun w ↦ attach_nn μ g e law.1 nn w.1 w.2,?_⟩
  rw [Fintype.sum_prod_type]
  simp only [extendMass,attach_left μ g e law.1 same,law.2]

theorem attach_draw {data : W → D → ℝ} {S : W → Prop} {μ : W → X → ℝ}
    {h : ℕ} (prior : Draws data S μ h)
    (g : X → A) (e : W → A → B → ℝ)
    (nn : ∀ w, S w → ∀ a b, 0 ≤ e w a b)
    (same : ∀ w, S w → ∀ a, ∑ b, e w a b = projectMass (μ w) g a)
    (index : A → B → D) (mark : ∀ w, S w → ∀ a b, e w a b = data w (index a b)) :
    Draws data S (fun w ↦ extendMass (μ w) g (e w)) (h+Fintype.card A*Fintype.card B) := by
  refine ⟨fun w hw ↦ extend_dist (prior.1 w hw) (nn w hw) (same w hw),?_⟩
  intro w hw z hz δ hd near
  have a := prior.2 w hw z hz δ hd near
  have b := sum_le_sum (s := univ) fun x _ ↦
    sum_le_sum (s := univ) fun y _ ↦ near (index x y)
  simp only [← mark w hw,← mark z hz,sum_const,card_univ,nsmul_eq_mul] at b
  refine (attach_gap (prior.1 w hw).1 (nn w hw) (nn z hz) (same w hw) (same z hz)).trans ?_
  rw [Nat.cast_add,Nat.cast_mul]
  unfold massGap at *
  linarith

theorem draw_stability {data : W → D → ℝ} {S : W → Prop} {μ : W → X → ℝ}
    {h : ℕ} (made : Draws data S μ h) {f : X → ℝ} (unit : ∀ x, |f x| ≤ 1)
    {w z : W} (hw : S w) (hz : S z) {δ : ℝ} (hd : 0 ≤ δ)
    (near : ∀ d, |data w d-data z d| ≤ δ) :
    |meanOf (μ w) f-meanOf (μ z) f| ≤ 2*h*δ :=
  (mean_gap _ _ f unit).trans (made.2 w hw z hz δ hd near)

theorem draw_unit {p : X → ℝ} (law : Dist p) {f : X → ℝ} (unit : ∀ x, |f x| ≤ 1) :
    |meanOf p f| ≤ 1 := by
  unfold meanOf
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← law.2]
  refine sum_le_sum fun x _ ↦ ?_
  rw [abs_mul,abs_of_nonneg (law.1 _)]
  exact mul_le_of_le_one_right (law.1 _) (unit x)

end
end BeeKEM.GateFlow
