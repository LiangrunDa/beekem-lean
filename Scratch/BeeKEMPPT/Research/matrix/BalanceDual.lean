import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Proofs.BeeKEM.Security.Balance
open Finset Set
open scoped BigOperators Classical

variable {I R : Type*} [Fintype I] [Fintype R] (z : I → R → ℝ)

def cost (w : I → ℝ) := ∑ i, (1 - w i)

def joint (w : I → ℝ) : (R → ℝ) × ℝ :=
  (fun j ↦ ∑ i, w i * z i j, cost w)

def Feasible (w : I → ℝ) : Prop :=
  w ∈ Set.Icc 0 1 ∧ ∀ j, ∑ i, w i * z i j = 0

def price (v : R → ℝ) : ℝ := ∑ i, min 1 (z i ⬝ᵥ v)

def optimum := sSup (Set.range (price z))

private theorem price_ceiling (v : R → ℝ) : price z v ≤ Fintype.card I := by
  refine (sum_le_sum fun _ _ ↦ min_le_left (1:ℝ) _).trans_eq ?_
  simp

theorem price_le (v : R → ℝ) : price z v ≤ optimum z :=
  le_csSup ⟨_, Set.forall_mem_range.mpr (price_ceiling z)⟩ (Set.mem_range_self v)

theorem optimum_le : optimum z ≤ Fintype.card I :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr (price_ceiling z))

omit [Fintype R] in
private theorem joint_convex : Convex ℝ (joint z '' Set.Icc 0 1) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, convex_Icc _ _ hx hy ha hb hab, ?_⟩
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · simp only [joint, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  · simp only [joint, cost, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by linarith

omit [Fintype R] in
private theorem joint_closed : IsClosed (joint z '' Set.Icc 0 1) := by
  have h : Continuous (joint z) := by unfold joint cost; fun_prop
  exact (isCompact_Icc.image h).isClosed

private theorem linear_form (f : StrongDual ℝ ((R → ℝ) × ℝ)) :
    ∃ a : R → ℝ, ∀ y : (R → ℝ) × ℝ, f y = y.1 ⬝ᵥ a + y.2 * f (0,1) := by
  refine ⟨fun j ↦ f (Pi.single j 1,0), fun y ↦ ?_⟩
  have eq : y = (∑ j, y.1 j • ((Pi.single j 1,0) : (R → ℝ) × ℝ)) + y.2 • (0,1) := by
    apply Prod.ext
    · funext i
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  calc
    f y = f ((∑ j, y.1 j • ((Pi.single j 1,0) : (R → ℝ) × ℝ)) + y.2 • (0,1)) :=
      congrArg f eq
    _ = _ := by simp only [map_add, map_sum, map_smul, smul_eq_mul, dotProduct]

private theorem dual_sum (w : I → ℝ) (v : R → ℝ) :
    (joint z w).1 ⬝ᵥ v + (joint z w).2 = ∑ i, (w i * (z i ⬝ᵥ v) + (1-w i)) := by
  simp only [joint, dotProduct, sum_mul, mul_assoc, mul_sum, cost, sum_add_distrib]
  rw [sum_comm]

theorem weak_duality {w : I → ℝ} (hw : Feasible z w) : optimum z ≤ cost w := by
  have eq : (joint z w).1 = 0 := funext hw.2
  refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun v ↦ ?_)
  have h := dual_sum z w v
  rw [eq, zero_dotProduct, zero_add] at h
  change price z v ≤ (joint z w).2
  rw [h]
  refine sum_le_sum fun i _ ↦ ?_
  have lo : 0 ≤ w i := hw.1.1 i
  have hi : w i ≤ 1 := hw.1.2 i
  rcases le_total 1 (z i ⬝ᵥ v) with h | h
  · rw [min_eq_left h]
    linarith [mul_le_mul_of_nonneg_left h lo]
  · rw [min_eq_right h]
    linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hi)]

private theorem attained : ((0, optimum z) : (R → ℝ) × ℝ) ∈ joint z '' Set.Icc 0 1 := by
  by_contra h
  obtain ⟨f,t,hf,sep⟩ := geometric_hahn_banach_point_closed (joint_convex z) (joint_closed z) h
  obtain ⟨a,ha⟩ := linear_form f
  let c := f (0,1)
  have origin : f (0,optimum z) = optimum z * c := by
    rw [ha, zero_dotProduct, zero_add]
  have zero : joint z 0 = (0, (Fintype.card I : ℝ)) := by
    apply Prod.ext
    · funext j
      simp [joint]
    · simp [joint,cost]
  have hc : 0 < c := by
    have lt := hf.trans (sep _ ⟨0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩)
    rw [zero, origin, ha (0, _), zero_dotProduct, zero_add] at lt
    change optimum z * c < (Fintype.card I : ℝ) * c at lt
    exact lt_of_not_ge fun hn ↦ lt.not_ge (mul_le_mul_of_nonpos_right (optimum_le z) hn)
  let v := c⁻¹ • a
  let w : I → ℝ := fun i ↦ if z i ⬝ᵥ v ≤ 1 then 1 else 0
  have hw : w ∈ Set.Icc 0 1 := by
    constructor <;> intro i <;> simp only [w, Pi.zero_apply, Pi.one_apply] <;>
      split <;> norm_num
  have choose : f (joint z w) = price z v * c := by
    have rep : a = c • v := (smul_inv_smul₀ hc.ne' a).symm
    have hh : (joint z w).1 ⬝ᵥ v + (joint z w).2 = price z v := by
      rw [dual_sum, price]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases he : z i ⬝ᵥ v ≤ 1
      · simp [w, he]
      · simp [w, he, min_eq_left (le_of_not_ge he)]
    rw [ha (joint z w), rep, dotProduct_smul, smul_eq_mul, ← hh]
    change c * _ + _ * c = _
    ring
  have lt := hf.trans (sep _ ⟨w, hw, rfl⟩)
  rw [origin, choose] at lt
  exact lt.not_ge (mul_le_mul_of_nonneg_right (price_le z v) hc.le)

theorem strong_duality : ∃ w, Feasible z w ∧ cost w = optimum z := by
  obtain ⟨w,hw,h⟩ := attained z
  exact ⟨w,⟨hw, fun j ↦ congrFun (congrArg Prod.fst h) j⟩, congrArg Prod.snd h⟩

end Proofs.BeeKEM.Security.Balance
