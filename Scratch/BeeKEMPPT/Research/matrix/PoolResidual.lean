import Scratch.BeeKEMPPT.Research.matrix.PoolTrace

noncomputable section
namespace Proofs.BeeKEM.Security.Pool
open Matrix Finset
open scoped Matrix BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {P : Operator I J}

def S (π : Draw I J) (a : Cell I J) := B π a - 1 / (Fintype.card J : ℝ)

def outside (P : Operator I J) (a b : Cell I J) := if a.1 = b.1 then 0 else P a b

theorem off_rows (h : Supported P) (a : Cell I J) : ∑ b, outside P a b = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun j _ ↦ ?_
  by_cases he : a.1 = j
  · simp [outside,he]
  · simpa only [outside,he,↓reduceIte] using row_block h.right a j

theorem off_cols (h : Supported P) (b : Cell I J) : ∑ a, outside P a b = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun j _ ↦ ?_
  by_cases he : j = b.1
  · simp [outside,he]
  · simpa only [outside,he,↓reduceIte] using col_block h.left b j

theorem vanish (h : Supported P) (f g : Cell I J → ℝ) :
    ∑ a, ∑ b, outside P a b * (f a + g b) = 0 := by
  simp only [mul_add,sum_add_distrib]
  have hr : ∑ a, ∑ b, outside P a b * f a = 0 := by
    simp only [← sum_mul, off_rows h, zero_mul, sum_const_zero]
  rw [hr,zero_add,sum_comm]
  simp only [← sum_mul, off_cols h, zero_mul, sum_const_zero]

def residual (π : Draw I J) (a b : Cell I J) : ℝ :=
  if a.1 = b.1 then B π a * B π b - pair a b else S π a * S π b

theorem centered (hm : 2 ≤ Fintype.card J) (h : Supported P) (π : Draw I J) :
    B π ⬝ᵥ (P *ᵥ B π) - P.trace / ((Fintype.card J : ℝ) - 1) =
       ∑ a, ∑ b, P a b * residual π a b := by
  have eq : P.trace / ((Fintype.card J : ℝ) - 1) = ∑ a, ∑ b, P a b * pair a b := by
    simp only [trace_row hm h.right, ← sum_div, Matrix.trace, diag_apply]
  let d : ℝ := 1 / Fintype.card J
  have point (a b : Cell I J) :
      P a b * (B π a * B π b) - P a b * pair a b =
        P a b * residual π a b + outside P a b * (d * B π a + (d * B π b - 2*d*d)) := by
    obtain ⟨i,u,v⟩ := a
    obtain ⟨j,r,t⟩ := b
    by_cases he : i = j
    · simp [residual,outside,he,mul_sub]
    · simp only [residual, outside,he,↓reduceIte,cross he,S,d]
      ring
  rw [eq, expand]
  simp only [← sum_sub_distrib,point,sum_add_distrib]
  rw [vanish h (fun a ↦ d * B π a) (fun b ↦ d * B π b - 2*d*d),add_zero]

end Proofs.BeeKEM.Security.Pool
