import Scratch.BeeKEMPPT.CrossScore

noncomputable section
namespace JointRows.Bee.CrossView

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)
open PairKernel Finset

def bit (y : W) : Bool :=
  (left (right y)).headD false == (right (left y)).headD false

def value (y : W) : ℝ := if bit y then 1 else 0

def both : Probe := fun u ↦ pure (bit u.1.2 && bit u.2)

theorem fast_both : Timely both := by
  unfold Timely
  realize_ppt [both,bit]

theorem represents (v : ℕ × W) :
    Represents (reveal p) both (ready4 p) v (fun _ : Unit ↦ value) := by
  refine ⟨fun _ ↦ 0,fun _ ↦ 0,fun y _ w _ ↦ ?_⟩
  simp only [prob,both,ProbComp.eval_pure,PMF.pure_apply,value]
  cases bit y <;> cases bit w <;> simp

theorem single (z : ℕ) {x : Detail} (hx : x ∈ (rows4 p z).support) (b : Bool) {y : W}
    (hy : y ∈ (law (reveal p) (z,visible p z x) b).support) :
    response (Hidden.readFull p) z x y = value y := by
  simp only [rows4,ProbComp.eval_bind,ProbComp.eval_pure,PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hx
  obtain ⟨a,ha,f,_,m,_,_,_,rfl⟩ := hx
  simp only [law,reveal,ProbComp.eval_bind,ProbComp.eval_pure,PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hy
  obtain ⟨y,hy,_,_,rfl⟩ := hy
  simp only [response,old,Hidden.out_bit,Hidden.matchBit,value,bit,visible,front,
    left_pair,right_pair,Hidden.swap_key p z ha hy]

theorem exact_residual (z : ℕ) :
    residual p (Hidden.readFull p) z (fun _ ↦ value) = 0 := by
  unfold residual mean
  refine sum_eq_zero fun x hx ↦ ?_
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun y hy ↦ ?_
  apply mul_eq_zero_of_right
  apply sub_eq_zero.mpr
  simp only [dom,mem_union,Set.Finite.mem_toFinset] at hy
  have h := (finite4 p z).mem_toFinset.mp hx
  exact hy.elim (single p z h true) (single p z h false)

end JointRows.Bee.CrossView
