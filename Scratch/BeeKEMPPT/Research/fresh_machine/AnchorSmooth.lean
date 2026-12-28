module

public import Scratch.BeeKEMPPT.Research.fresh_machine.AnchorExact
public import Scratch.BeeKEMPPT.Research.fresh_machine.Attach

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {K L A : Type} [Fintype K] [Fintype L]

def blend (d γ t : ℝ) := (t+γ/d)/(1+γ)

def ceilingLog (d γ : ℝ) := -log (γ/d/(1+γ))

theorem blend_pos {d γ t : ℝ} (hd : 1 ≤ d) (hg : 0 < γ) (ht : 0 ≤ t) :
    0 < blend d γ t := by
  have := zero_lt_one.trans_le hd
  unfold blend
  positivity

theorem blend_cost {d γ t : ℝ} (hd : 1 ≤ d) (hg : 0 < γ) (ht : 0 < t) :
    log t - log (blend d γ t) ≤ γ := by
  have := zero_lt_one.trans_le hd
  have z := log_le_log (div_pos ht (by positivity : 0 < 1+γ))
    (show t/(1+γ) ≤ blend d γ t from
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  rw [log_div ht.ne' (by positivity)] at z
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+γ)]

theorem blend_bound {d γ t : ℝ} (hd : 1 ≤ d) (hg : 0 < γ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |log (blend d γ t)| ≤ ceilingLog d γ := by
  have := zero_lt_one.trans_le hd
  have u : blend d γ t ≤ 1 := by
    rw [blend,div_le_iff₀ (by positivity),one_mul]
    exact add_le_add ht.2 (div_le_self hg.le hd)
  have z : γ/d/(1+γ) ≤ blend d γ t :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left ht.1) (by positivity)
  rw [abs_of_nonpos (log_nonpos (blend_pos hd hg ht.1).le u),ceilingLog]
  exact neg_le_neg (log_le_log (by positivity) z)

def smoothing (g : L → K → A) (v : L → A → ℝ) (d γ : ℝ) (k : K) :=
  ∏ l, blend d γ (v l (g l k))

omit [Fintype K] in
theorem smoothing_pos (g : L → K → A) (v : L → A → ℝ)
    {d γ : ℝ} (hd : 1 ≤ d) (hg : 0 < γ) (hv : ∀ l a, v l a ∈ Set.Icc (0:ℝ) 1) (k : K) :
    0 < smoothing g v d γ k :=
  prod_pos (fun _ _ ↦ blend_pos hd hg (hv _ _).1)

theorem smoothing_fee {r : K → ℝ} (hr : Dist r)
    (g : L → K → A) (v : L → A → ℝ) (law : ∀ k, r k = ∏ l, v l (g l k))
    {d γ : ℝ} (hd : 1 ≤ d) (hg : 0 < γ) (hv : ∀ l a, v l a ∈ Set.Icc (0:ℝ) 1) :
    divergence r (smoothing g v d γ) ≤ Fintype.card L * γ := by
  have a (k : K) (_ : k ∈ univ) :
      xlog (r k) - r k * log (smoothing g v d γ k) ≤ r k * (Fintype.card L * γ) := by
    by_cases z : r k = 0
    · simp [z]
    have nz : ∀ l ∈ univ, v l (g l k) ≠ 0 := prod_ne_zero_iff.mp (by rw [← law]; exact z)
    have e : log (r k) = ∑ l, log (v l (g l k)) := by rw [law,log_prod nz]
    have b : ∀ l ∈ univ, blend d γ (v l (g l k)) ≠ 0 :=
      fun _ _ ↦ (blend_pos hd hg (hv _ _).1).ne'
    rw [xlog,← mul_sub,e,smoothing,log_prod b,← sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (hr.1 k)
    have w := sum_le_sum (s := univ) fun l hl ↦
      blend_cost hd hg ((hv l (g l k)).1.lt_of_ne (nz l hl).symm)
    simpa only [sum_const,card_univ,nsmul_eq_mul] using w
  have u := sum_le_sum a
  rwa [← sum_mul,hr.2,one_mul] at u

variable [Fintype A] [DecidableEq A]

def marginalError (p r : K → ℝ) (g : K → A) :=
  ∑ a, |projectMass p g a - projectMass r g a|

theorem mean_project (p : K → ℝ) (g : K → A) (f : A → ℝ) :
    meanOf p (f ∘ g) = meanOf (projectMass p g) f := by
  unfold meanOf projectMass
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := (univ : Finset A))]
  simp

theorem marginal_gap (p r : K → ℝ) (g : K → A) {f : A → ℝ} {v : ℝ}
    (h : ∀ a, |f a| ≤ v) :
    meanOf r (f ∘ g) - meanOf p (f ∘ g) ≤ marginalError p r g * v := by
  rw [mean_project,mean_project,marginalError,sum_mul,meanOf,meanOf,← sum_sub_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  rw [← sub_mul,abs_sub_comm]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h a) (abs_nonneg _)

theorem smooth_divergence {p r : K → ℝ} (hr : Dist r)
    (g : L → K → A) (v : L → A → ℝ) (law : ∀ k, r k = ∏ l, v l (g l k))
    {d γ : ℝ} (hd : 1 ≤ d) (hg : 0 < γ) (hv : ∀ l a, v l a ∈ Set.Icc (0:ℝ) 1)
    (small : lawEntropy r ≤ lawEntropy p) :
    divergence p (smoothing g v d γ) ≤
      Fintype.card L * γ + (∑ l, marginalError p r (g l)) * ceilingLog d γ := by
  let φ := fun l ↦ (fun a ↦ log (blend d γ (v l a))) ∘ g l
  have b (k : K) : smoothing g v d γ k ≠ 0 := (smoothing_pos g v hd hg hv k).ne'
  have e (k : K) (_ : smoothing g v d γ k ≠ 0) :
      log (smoothing g v d γ k) = ∑ l, φ l k :=
    log_prod (prod_ne_zero_iff.mp (b k))
  rw [compare_anchor p r,factors φ e (fun k z ↦ (b k z).elim) (fun k z ↦ (b k z).elim),
    sum_mul]
  apply add_le_add
  · linarith [smoothing_fee hr g v law hd hg hv]
  · exact sum_le_sum fun l _ ↦ marginal_gap _ _ _ (fun a ↦ blend_bound hd hg (hv l a))

end
end BeeKEM.GateFlow
