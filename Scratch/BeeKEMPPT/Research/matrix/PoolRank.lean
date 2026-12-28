import Scratch.BeeKEMPPT.Research.matrix.PoolWeighted
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace

noncomputable section
namespace Proofs.BeeKEM.Security.Pool
open Matrix Finset
open scoped Matrix BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem table_center (π : Draw I J) : C I J *ᵥ B π = S π := by
  funext ⟨i,u,v⟩
  rw [action]
  have term (r : J) : ∑ t, H u r * H v t * B π (i,r,t) = H u r * H v (π i r) := by
    simp [B, mul_ite]
  simp_rw [term]
  have sum : ∑ r, H v (π i r) = 0 := (Equiv.sum_comp (π i) (H v)).trans (H_sum v)
  have eq (r : J) : H u r * H v (π i r) =
      (if u = r then H v (π i r) else 0) - (1/Fintype.card J) * H v (π i r) := by
    rw [H, sub_mul, ite_mul, one_mul, zero_mul]
  simp only [eq,sum_sub_distrib, ← mul_sum,sum,mul_zero,sub_zero]
  simp [S,B,H,eq_comm]

def capacity (I J : Type*) [Fintype I] [Fintype J] : ℝ :=
  (Fintype.card I : ℝ) * ((Fintype.card J : ℝ)-1)^2

theorem full (hm : 2 ≤ Fintype.card J) (π : Draw I J) :
    B π ⬝ᵥ (C I J *ᵥ B π) = capacity I J / ((Fintype.card J : ℝ)-1) := by
  have h : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hm
  have hp : 0 < (Fintype.card J : ℝ) := by linarith
  have hp' : 0 < (Fintype.card J : ℝ)-1 := by linarith
  have term (a : Cell I J) : B π a * S π a = B π a * (1-1/Fintype.card J) := by
    simp only [B,S]; split <;> simp
  rw [table_center,dotProduct]
  simp only [term,← sum_mul,Fintype.sum_prod_type,row,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [capacity]
  field_simp

omit [DecidableEq I] [DecidableEq J] in
theorem rank_trace {P : Operator I J} (hid : P * P = P) : P.trace = (P.rank : ℝ) := by
  have proj : IsIdempotentElem (P.mulVecLin : Module.End ℝ (Cell I J → ℝ)) := by
    change (P.mulVecLin.comp P.mulVecLin) = P.mulVecLin
    rw [← Matrix.mulVecLin_mul, hid]
  rw [← Matrix.trace_mulVecLin_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr proj).trace, Matrix.finrank_range_mulVecLin]

def energy (P : Operator I J) (x : Cell I J → ℝ) :=
  ∑ a, (((C I J - P) *ᵥ x) a)^2

theorem energy_eq {P : Operator I J} (hs : Supported P) (hid : P * P = P)
    (sym : Pᵀ = P) (x : Cell I J → ℝ) :
    energy P x = x ⬝ᵥ (C I J *ᵥ x) - x ⬝ᵥ (P *ᵥ x) := by
  have hid' : (C I J - P)*(C I J - P) = C I J - P := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,idem,hs.left,hs.right,hid,sub_self,sub_zero]
  have sym' : (C I J - P)ᵀ = C I J - P := by rw [transpose_sub,transpose,sym]
  let Q := C I J - P
  change ∑ a, ((Q *ᵥ x) a)^2 = _
  have hq : ∑ a, ((Q *ᵥ x) a)^2 = (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by simp only [dotProduct,sq]
  rw [hq,dotProduct_mulVec,← vecMul_transpose,vecMul_vecMul]
  change (x ᵥ* (Qᵀ * Q)) ⬝ᵥ x = _
  rw [show Qᵀ = Q from sym',show Q*Q = Q from hid',← dotProduct_mulVec]
  rw [show Q = C I J - P from rfl, sub_mulVec, dotProduct_sub]

end Proofs.BeeKEM.Security.Pool
