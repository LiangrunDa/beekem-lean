module

public import Scratch.BeeKEMPPT.Research.fresh_machine.GatePaths
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

namespace BeeKEM.GateFlow

open Real Set

noncomputable section

def ridge (x : ℝ) := binEntropy x + 2*x^2

def slope (x : ℝ) := (log (1-x) - log x) + 4*x

theorem curvature : ConcaveOn ℝ (Icc 0 1) ridge := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (f' := slope) (f'' := fun x ↦ (-1)/(1-x) - (1/x) + 4)
  · exact (binEntropy_continuous.add (continuous_const.mul (continuous_id'.pow 2))).continuousOn
  · intro x hx
    rw [interior_Icc,mem_Ioo] at hx
    have e := (hasDerivAt_binEntropy hx.1.ne' hx.2.ne).add
      (((hasDerivAt_id' x).pow 2).const_mul 2)
    apply HasDerivAt.hasDerivWithinAt
    unfold ridge slope
    convert e using 1
    ring
  · intro x hx
    rw [interior_Icc,mem_Ioo] at hx
    have e := ((((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr hx.2).ne').sub
      ((hasDerivAt_id' x).log hx.1.ne')).add ((hasDerivAt_id' x).const_mul 4)
    apply HasDerivAt.hasDerivWithinAt
    unfold slope
    convert e using 1
    ring
  · intro x hx
    rw [interior_Icc,mem_Ioo] at hx
    have a : 0 < 1-x := sub_pos.mpr hx.2
    have b := hx.1
    field_simp
    nlinarith [sq_nonneg (2*x-1)]

theorem binary_gain {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    2*a*b*(x-y)^2 ≤ binEntropy (a*x+b*y) - (a*binEntropy x+b*binEntropy y) := by
  have e := curvature.2 hx hy ha hb h
  simp only [smul_eq_mul,ridge] at e
  have z : a*x^2+b*y^2-(a*x+b*y)^2=a*b*(x-y)^2 := by
    linear_combination (-a*x^2-b*y^2)*h
  linarith

theorem binary_shortfall {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    1-2*(log 2-binEntropy a) ≤ 4*a*b := by
  have A : a ∈ Icc (0:ℝ) 1 := ⟨ha,by linarith⟩
  have B : 1-a ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have w := binary_gain (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) A B
  rw [binEntropy_one_sub,show (1:ℝ)/2*a+(1:ℝ)/2*(1-a)=2⁻¹ by ring,binEntropy_two_inv] at w
  nlinarith [congrArg (fun x : ℝ ↦ x*a) h]

theorem cost_binary (x : ℝ) : cost x (1-x) = binEntropy x := by
  simp [cost,xlog,binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  ring

theorem cost_weighted (x t : ℝ) : cost (x*t) ((1-x)*t) = t * binEntropy x := by
  rw [cost_scale,cost_binary,mul_comm]

end
end BeeKEM.GateFlow
