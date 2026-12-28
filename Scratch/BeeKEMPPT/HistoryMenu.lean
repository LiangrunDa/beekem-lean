import Scratch.BeeKEMPPT.PublicHistory
import Scratch.BeeKEMPPT.LabelPrivacy

noncomputable section
namespace JointRows.Bee.History

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open Trained (Train Valid loaded view)
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

abbrev ListAt := ((ℕ × W) × ℕ) → W
abbrev Quick (u : ListAt) :=
  ComputableInPolyTime u (encProd (encProd encUnary encBits) encUnary) encBits

def inspect (u : ListAt) : Menu := fun v ↦ pure (Hidden.matchBit p v.1.1.1 (u v.1) v.2)

theorem timed (u : ListAt) (hu : Quick u) : Uniform (inspect p u) := by
  have hs := p.good.time.share
  unfold Uniform
  unfold Quick at hu
  realize_ppt [inspect,Hidden.matchBit]

theorem original (t : Train) (z : ℕ) {s : State} (hs : s ∈ (records p t z).support) :
    s.1 ∈ (ProbComp.eval (gen p z)).support := by
  simp only [records,loaded,draw,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hs
  obtain ⟨a,ha,_,_,rfl⟩ := hs
  exact ha

private theorem bit_fair (n : ℕ) (h : 0 < n) (b : Bool) :
    (((BitString.uniformList n).bind fun u ↦
      PMF.pure (b == u.headD false)) true).toReal = 1 / 2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  simp only [BitString.uniformList_succ,PMF.bind_bind,PMF.bind_map,Function.comp_def,
    List.headD_cons,PMF.bind_const,PMF.uniformOfFintype_bind_apply_toReal,
    Fintype.sum_bool,Fintype.card_bool,PMF.pure_apply]
  cases b <;> simp

theorem chosen_bias (u : ListAt) (z : ℕ) (hz : 0 < bits z) (s : State) (i : ℕ)
    (ha : s.1 ∈ (ProbComp.eval (gen p z)).support)
    (eq : u ((z,field z s),i) = s.1.2) :
    bias (labels p) (atRow (inspect p u) i) (z,field z s) = 1 / 2 := by
  have hp : left (field z s) = s.1.1 := left_pair _ _
  simp only [bias,trial,labels,atRow,inspect,Hidden.matchBit,eq,ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind,PMF.pure_bind, hp,
    left_pair, right_pair, ite_true, Bool.false_eq_true, ite_false, PMF.bind_const]
  let μ := ProbComp.eval (gen p z)
  have ht : (μ.bind fun b ↦ PMF.pure ((p.program.share (z,b.1,s.1.2)).headD false ==
      (p.program.share (z,s.1.1,b.2)).headD false)) = PMF.pure true := by
    rw [← PMF.bind_const μ (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun b hb ↦ ?_
    rw [Hidden.swap_key p z ha hb,beq_self_eq_true]
  rw [ht, PMF.pure_apply,ite_eq_left rfl, ENNReal.toReal_one,
    PMF.bind_apply_toReal_tsum]
  simp only [bit_fair _ hz,tsum_mul_right,PMF.tsum_toReal]
  norm_num

end JointRows.Bee.History
