module

public import Scratch.BeeKEMPPT.Research.fresh_machine.GateMass

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

def rows (x : A → B → ℝ) (a : A) := ∑ b, x a b
def cols (x : A → B → ℝ) (b : B) := ∑ a, x a b
def entire (x : A → B → ℝ) := ∑ a, rows x a

def defect (x : A → B → ℝ) :=
  (∑ a, ∑ b, xlog (x a b)) - ∑ a, xlog (rows x a) - ∑ b, xlog (cols x b) +
    xlog (entire x)

theorem rectangle_gibbs {x r c m : ℝ} (hx : 0 ≤ x) (hr : x ≤ r) (hc : x ≤ c)
    (hm : r ≤ m) : x*(log r + log c - log m) - xlog x ≤ r*c*m⁻¹ - x := by
  rcases hx.eq_or_lt with e|e
  · subst x
    have u := hr.trans hm
    simp only [zero_mul,xlog_zero,sub_zero]
    positivity
  have a := e.trans_le hr
  have b := e.trans_le hc
  have d := a.trans_le hm
  have h := gibbs hx (mul_pos (mul_pos a b) (inv_pos.mpr d))
  rw [log_mul (mul_pos a b).ne' (by positivity),log_mul a.ne' b.ne',log_inv,← sub_eq_add_neg] at h
  exact h

theorem defect_nn (x : A → B → ℝ) (nn : ∀ a b, 0 ≤ x a b) : 0 ≤ defect x := by
  have hr (a : A) (b : B) : x a b ≤ rows x a :=
    single_le_sum (f := fun j ↦ x a j) (fun j _ ↦ nn _ _) (mem_univ b)
  have hc (a : A) (b : B) : x a b ≤ cols x b :=
    single_le_sum (f := fun i ↦ x i b) (fun i _ ↦ nn _ _) (mem_univ a)
  have hm (a : A) : rows x a ≤ entire x :=
    single_le_sum (f := rows x) (fun i _ ↦ sum_nonneg fun j _ ↦ nn i j) (mem_univ a)
  have q := sum_le_sum (s := univ) fun a _ ↦ sum_le_sum (s := univ) fun b _ ↦
    rectangle_gibbs (nn a b) (hr a b) (hc a b) (hm a)
  have c : ∑ b, cols x b = entire x := sum_comm
  have d : (∑ a, ∑ b, x a b * log (cols x b)) = ∑ b, xlog (cols x b) := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ ↦ (sum_mul _ _ _).symm
  have s : (∑ a, ∑ b, x a b * log (rows x a)) = ∑ a, xlog (rows x a) := by
    exact sum_congr rfl fun a _ ↦ (sum_mul _ _ _).symm
  have f : (∑ a, ∑ b, x a b * log (entire x)) = xlog (entire x) := by
    simp only [← sum_mul]
    rfl
  have e : (∑ a, ∑ b, rows x a * cols x b * (entire x)⁻¹) = entire x := by
    simp only [← sum_mul,← mul_sum,c]
    change entire x * entire x * (entire x)⁻¹ = entire x
    by_cases h : entire x = 0
    · simp [h]
    · field_simp
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at q
  rw [d,s,f,e] at q
  change _ ≤ entire x - entire x at q
  unfold defect
  linarith

theorem defect_uniform (q : ℝ) : defect (fun (_ : A) (_ : B) ↦ q) = 0 := by
  simp only [defect,entire,rows,cols,sum_const,card_univ,nsmul_eq_mul,xlog_mul]
  ring

def rowInfo (x y : A → B → ℝ) := ∑ a, cost (rows x a) (rows y a)
def colInfo (x y : A → B → ℝ) := ∑ b, cost (cols x b) (cols y b)
def entries (x y : A → B → ℝ) := ∑ a, ∑ b, cost (x a b) (y a b)

theorem square_identity (x y : A → B → ℝ) :
    rowInfo x y + colInfo x y - cost (entire x) (entire y) - entries x y =
      defect x + defect y - defect (fun a b ↦ x a b + y a b) := by
  simp only [rowInfo,colInfo,entries,cost,defect,entire,rows,cols,sum_sub_distrib,
    sum_add_distrib]
  ring

theorem square_submodular (x y : A → B → ℝ) (hx : ∀ a b, 0 ≤ x a b)
    (hy : ∀ a b, 0 ≤ y a b) (q : ℝ) (uniform : ∀ a b, x a b + y a b = q) :
    cost (entire x) (entire y) + entries x y ≤ rowInfo x y + colInfo x y := by
  have h := square_identity x y
  simp_rw [uniform] at h
  rw [defect_uniform] at h
  linarith [defect_nn x hx,defect_nn y hy]

end
end BeeKEM.GateFlow
