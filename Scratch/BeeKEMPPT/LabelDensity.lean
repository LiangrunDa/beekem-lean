import Scratch.BeeKEMPPT.LabelPrivacy

noncomputable section
namespace JointRows.Bee.Hidden

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open PairKernel Finset
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

private theorem first_eq (n : ℕ) (key pub y : W) (b : W → Bool)
    (he : ∀ c u, b (pair pub (c :: u)) = (key.headD false == c)) :
    (((BitString.uniformList (n+1)).bind fun u ↦
      PMF.pure (pair pub (patch key u))) y).toReal =
      (if b y then 2 else (0 : ℝ)) * (((BitString.uniformList (n+1)).bind fun u ↦
        PMF.pure (pair pub u)) y).toReal := by
  let f := fun c : Bool ↦ (BitString.uniformList n).bind fun u ↦ PMF.pure (pair pub (c :: u))
  have zero (c : Bool) (h : b y ≠ (key.headD false == c)) : (f c y).toReal = 0 := by
    suffices h₁ : f c y = 0 by rw [h₁,ENNReal.toReal_zero]
    apply ((f c).apply_eq_zero_iff _).mpr
    intro h₂
    obtain ⟨u,_,h₃⟩ := (PMF.mem_support_bind_iff _ _ _).mp h₂
    rw [(PMF.mem_support_pure_iff _ _).mp h₃] at h
    exact h (he c u)
  simp only [BitString.uniformList_succ,PMF.bind_bind,PMF.bind_map,Function.comp_def,
    patch,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.tail_cons,
    PMF.bind_const, PMF.uniformOfFintype_bind_apply_toReal, Fintype.sum_bool,
    Fintype.card_bool]
  change (f (key.headD false) y).toReal =
    (if b y then 2 else (0 : ℝ)) * (((f true y).toReal + (f false y).toReal) / (2 : ℕ))
  cases h : b y <;> cases h' : key.headD false <;>
    simp only [h,h'] at zero <;> norm_num [zero] <;> ring

private theorem fixed (z : ℕ) (hz : 0 < bits z) (a q : W × W)
    (ha : a ∈ (ProbComp.eval (gen p z)).support) (hq : q ∈ (ProbComp.eval (gen p z)).support)
    (y : W) :
    (((BitString.uniformList (bits z)).bind fun u ↦
      PMF.pure (pair q.1 (patch (p.program.share (z,a.1,q.2)) u))) y).toReal =
      (if matchBit p z a.2 y then 2 else (0 : ℝ)) *
        (((BitString.uniformList (bits z)).bind fun u ↦ PMF.pure (pair q.1 u)) y).toReal := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  rw [hn]
  refine first_eq n _ _ _ _ fun c u ↦ ?_
  simp only [matchBit,left_pair,right_pair,List.headD_cons,swap_key p z ha hq]

theorem row_key (z : ℕ) {x : Row} (hx : x ∈ (rows p z).support) :
    x.1 ∈ (ProbComp.eval (gen p z)).support := by
  simp only [rows,ProbComp.eval_bind,ProbComp.eval_pure,PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hx
  obtain ⟨_,ha,_,_,_,_,_,_,rfl⟩ := hx
  exact ha

theorem density (z : ℕ) (hz : 0 < bits z) {x : Row} (hx : x ∈ (rows p z).support) (y : W) :
    (law (aux p) (z,seen z x) true y).toReal =
      (if matchBit p z x.1.2 y then 2 else (0 : ℝ)) *
        (law (labels p) (z,seen z x) false y).toReal := by
  simp only [law,aux,labels,ProbComp.eval_bind,ProbComp.eval_pure,BitString.eval_sampleList,
    seen,left_pair,right_pair, Bool.false_eq_true,ite_false,ite_true,PMF.bind_const]
  rw [PMF.bind_apply_toReal_tsum,PMF.bind_apply_toReal_tsum,← tsum_mul_left]
  apply tsum_congr
  intro q
  by_cases hq : q ∈ (ProbComp.eval (gen p z)).support
  · rw [fixed p z hz x.1 q (row_key p z hx) hq, mul_left_comm]
  · rw [((ProbComp.eval (gen p z)).apply_eq_zero_iff _).mpr hq,
      ENNReal.toReal_zero,zero_mul,zero_mul,mul_zero]

end JointRows.Bee.Hidden
