import Scratch.BeeKEMPPT.HiddenLabel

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

def matchBit (z : ℕ) (priv y : W) : Bool :=
  (p.program.share (z, left y, priv)).headD false == (right y).headD false

def readBare : Reader := fun v ↦ pure (matchBit p v.1.1 (right (left (right v.1.2))) v.2)
def readFull : Reader := fun v ↦ pure (matchBit p v.1.1 (right (left (left (right v.1.2)))) v.2)

theorem fastBare : Fast (readBare p) := by
  have hs := p.good.time.share
  unfold Fast
  realize_ppt [readBare,matchBit]

theorem fastFull : Fast (readFull p) := by
  have hs := p.good.time.share
  unfold Fast
  realize_ppt [readFull,matchBit]

theorem same_rate (b : Bool) (z : ℕ) :
    rate (rows p) full (labels p) (readFull p) b z =
      rate (rows p) Trained.bare (labels p) (readBare p) b z := by
  simp only [rate,trial,labels,full,Trained.bare,readFull,readBare,left_pair,right_pair]

theorem patch_law (n : ℕ) (x : W) :
    ((BitString.uniformList n).bind fun t ↦
      (BitString.uniformList n).bind fun u ↦ PMF.pure (pair x (patch t u))) =
      (BitString.uniformList n).bind fun u ↦ PMF.pure (pair x u) := by
  cases n
  · simp only [BitString.uniformList_zero,PMF.pure_bind]; rfl
  · simp only [BitString.uniformList_succ,PMF.bind_bind,PMF.bind_map,Function.comp_def,
      patch,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,List.tail_cons,
      PMF.bind_const]

theorem fair (v : ℕ × W) : law (aux p) v false = law (labels p) v false := by
  simp only [law,aux,labels,ProbComp.eval_bind,ProbComp.eval_pure,BitString.eval_sampleList,
    Bool.false_eq_true,ite_false,patch_law]

theorem dom_subset (v : ℕ × W) :
    dom (aux p) (readyAux p) v ⊆ dom (labels p) (ready p) v := by
  intro y hy
  apply inside _ _ _ false
  simp only [dom,mem_union,Set.Finite.mem_toFinset] at hy
  rcases hy with hy|hy
  · simp only [law,aux,labels,ProbComp.eval_bind,ProbComp.eval_pure,BitString.eval_sampleList,
      Bool.false_eq_true,ite_false,ite_true,PMF.mem_support_bind_iff,
      BitString.mem_support_uniformList_iff,PMF.mem_support_pure_iff] at hy ⊢
    obtain ⟨s,hs,_,_,u,hu,rfl⟩ := hy
    refine ⟨s,hs,patch (p.program.share (v.1,left (left (right v.2)),s.2)) u,?_,rfl⟩
    cases u <;> exact hu
  · rw [← fair]
    exact hy

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem original_secure (hk : HKR S w) :
    Negligible (gap (rows p) full (labels p) (readFull p)) := by
  have h := Trained.bare_secure p hk _ (fastBare p)
  unfold gap
  simp_rw [same_rate]
  exact h

end JointRows.Bee.Hidden
