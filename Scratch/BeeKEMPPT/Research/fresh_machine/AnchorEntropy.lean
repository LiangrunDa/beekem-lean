module

public import Scratch.BeeKEMPPT.Research.fresh_machine.ForestRead

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

theorem root_cost {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (cover : y = 0 → x = 0) :
    (√x-√y)^2 ≤ xlog x - x*log y + y-x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,sq_sqrt hy]
  have p : 0 < y := hy.lt_of_ne (fun z ↦ h.ne (cover z.symm).symm)
  have a := gibbs hx (mul_pos (sqrt_pos.mpr h) (sqrt_pos.mpr p))
  rw [log_mul (sqrt_pos.mpr h).ne' (sqrt_pos.mpr p).ne',log_sqrt hx,log_sqrt hy] at a
  unfold xlog at *
  nlinarith only [a,sq_sqrt hx,sq_sqrt hy]

theorem abs_cost {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (cover : y = 0 → x = 0) (s : ℝ) :
    s*|x-y| ≤ xlog x - x*log y + (y-x) + (s^2/2)*(x+y) := by
  have v : (√x+√y)^2 ≤ 2*(x+y) := by
    nlinarith only [sq_nonneg (√x-√y),sq_sqrt hx,sq_sqrt hy]
  have a := mul_le_mul_of_nonneg_left v (sq_nonneg s)
  have c := root_cost hx hy cover
  have d : s*((√x)^2-(√y)^2) = s*(x-y) := by rw [sq_sqrt hx,sq_sqrt hy]
  rcases le_total x y with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    nlinarith only [a,c,d,sq_nonneg (2*(√x-√y)+s*(√x+√y))]
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    nlinarith only [a,c,d,sq_nonneg (2*(√x-√y)-s*(√x+√y))]

variable {K : Type} [Fintype K]

def Dist (p : K → ℝ) := (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1

def meanOf (p f : K → ℝ) := ∑ k, p k * f k

def lawEntropy (p : K → ℝ) := -(∑ k, xlog (p k))

def divergence (p q : K → ℝ) := ∑ k, (xlog (p k) - p k * log (q k))

theorem gap_cost {p q f : K → ℝ} (hp : Dist p) (hq : Dist q)
    (cover : ∀ k, q k = 0 → p k = 0) (hb : ∀ k, |f k| ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) :
    s*|meanOf p f-meanOf q f| ≤ divergence p q + s^2 := by
  have a := sum_le_sum (s := univ) fun k _ ↦ abs_cost (hp.1 k) (hq.1 k) (cover k) s
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,
    sum_sub_distrib,sum_sub_distrib,hp.2,hq.2] at a
  have e : |meanOf p f-meanOf q f| ≤ ∑ k, |p k-q k| := by
    unfold meanOf
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro k _
    rw [← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb k)
  rw [divergence,sum_sub_distrib]
  linarith only [a,mul_le_mul_of_nonneg_left e hs]

theorem compare_anchor (p r q : K → ℝ) :
    divergence p q = lawEntropy r - lawEntropy p + divergence r q +
      (meanOf r (fun k ↦ log (q k)) - meanOf p (fun k ↦ log (q k))) := by
  simp only [divergence,lawEntropy,meanOf,sum_sub_distrib]
  ring

theorem factors {L : Type} [Fintype L] {r p q : K → ℝ} (φ : L → K → ℝ)
    (hf : ∀ k, q k ≠ 0 → log (q k) = ∑ l, φ l k)
    (pr : ∀ k, q k = 0 → r k = 0) (pp : ∀ k, q k = 0 → p k = 0) :
    meanOf r (fun k ↦ log (q k)) - meanOf p (fun k ↦ log (q k)) =
      ∑ l, (meanOf r (φ l) - meanOf p (φ l)) := by
  have u (x : K → ℝ) (h : ∀ k, q k = 0 → x k = 0) :
      meanOf x (fun k ↦ log (q k)) = ∑ l, meanOf x (φ l) := by
    unfold meanOf
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sum]
    by_cases e : q k = 0
    · rw [h k e,zero_mul,zero_mul]
    · exact congrArg (x k * ·) (hf k e)
  rw [sum_sub_distrib,u r pr,u p pp]

theorem factor_cost {L : Type} [Fintype L] (φ : L → K → ℝ)
    {p r q f : K → ℝ} (hp : Dist p) (hq : Dist q)
    (pr : ∀ k, q k = 0 → r k = 0) (pp : ∀ k, q k = 0 → p k = 0)
    (hf : ∀ k, q k ≠ 0 → log (q k) = ∑ l, φ l k)
    (hb : ∀ k, |f k| ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    s*|meanOf p f-meanOf q f| ≤ lawEntropy r - lawEntropy p + divergence r q +
      (∑ l, (meanOf r (φ l) - meanOf p (φ l))) + s^2 := by
  rw [← factors φ hf pr pp,← compare_anchor p r q]
  exact gap_cost hp hq pp hb hs

end
end BeeKEM.GateFlow
