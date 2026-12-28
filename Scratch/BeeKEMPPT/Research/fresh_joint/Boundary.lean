module

public import Scratch.BeeKEMPPT.Research.fresh_joint.Rectangle
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace JointRows.Bee.Rect

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (right right_pair)
open scoped BigOperators

def firstBit : Reader := fun i ↦ pure ((right i.2).headD false)

theorem firstBit_fast : Fast firstBit := by
  unfold Fast
  realize_ppt [firstBit]

private theorem fair_half (n : ℕ) (hn : 0 < n) :
    (𝔼 t : Tape n, (if (List.ofFn t).headD false then (1 : ℝ) else 0)) = 1 / 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have eq := eval_tape (k+1) (fun w ↦ PMF.pure (w.headD false))
  simp only [BitString.uniformList_succ,PMF.bind_bind,PMF.bind_map,Function.comp_def,
    List.headD_cons,PMF.bind_const,PMF.uniformOfFintype_bind_apply_toReal,
    Fintype.sum_bool,Fintype.card_bool,PMF.pure_apply] at eq
  simpa [apply_ite ENNReal.toReal] using eq.symm

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r) (z : ℕ)

theorem fixed_energy (hz : 0 < bits z) (a : Seed S z) (x : Branch S z) (q : Seed S z) :
    edge p false firstBit z a x q ^ 2 = 1 / 4 := by
  simp only [edge,response,prob,firstBit,right_pair,ProbComp.eval_pure,PMF.pure_apply,
    Finset.expect_sub_distrib,Fintype.expect_const]
  simp only [apply_ite ENNReal.toReal,ENNReal.toReal_one,ENNReal.toReal_zero,Bool.true_eq]
  rw [fair_half _ hz]
  split <;> norm_num

theorem fixed_zero (hz : bits z = 0) (priv : Bool) (d : Reader)
    (a : Seed S z) (x : Branch S z) (q : Seed S z) : edge p priv d z a x q = 0 := by
  have hk : share p z x.2.1 q = [] := by
    rw [← List.length_eq_zero_iff]
    simp only [share,key,p.good.keys z,p.good.share z,List.length_ofFn,hz]
  have hu (u : Tape (bits z)) : List.ofFn u = [] := by
    rw [← List.length_eq_zero_iff,List.length_ofFn,hz]
  simp only [edge,hk,hu,sub_self,Fintype.expect_const]

theorem energy :
    (𝔼 a, 𝔼 x, 𝔼 q, edge p false firstBit z a x q ^ 2) =
      if bits z = 0 then 0 else 1 / 4 := by
  split
  · rename_i hz
    simp only [fixed_zero p z hz,zero_pow (by decide : 2 ≠ 0),Fintype.expect_const]
  · rename_i hz
    simp only [fixed_energy p z (Nat.pos_of_ne_zero hz),Fintype.expect_const]

end JointRows.Bee.Rect

#print axioms JointRows.Bee.Rect.firstBit_fast
#print axioms JointRows.Bee.Rect.energy
