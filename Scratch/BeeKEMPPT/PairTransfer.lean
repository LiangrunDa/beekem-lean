import Scratch.BeeKEMPPT.PairLinear
import Scratch.BeeKEMPPT.Research.global.CipherMeanSmall
import Scratch.BeeKEMPPT.Research.moments.PublicMean

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private Phase.Private.Window Levels.Family
open scoped NNReal ENNReal BigOperators Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000

namespace Run
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type} (g : Run P bits σ)

theorem linear_balance :
    remainder g.S g.W g.D g.N g.q g.L g.A (fun _ _ _ _ _ _ => 1) g.z g.k =
      Public.Mean.value g + g.linearPrivate + Cipher.Mean.value g := by
  rw [← g.mean_eq]
  simp only [g.mean_fixed, g.separate_key, expect_add_distrib]
  rfl

theorem linear_bound :
    |diagonal g.S g.W g.D g.N g.q g.L g.A g.z g.k - g.linearPrivate| ≤
      Real.sqrt (mixed g.S g.W g.D g.N g.q g.L g.A g.z g.k) +
        (|Public.Mean.value g| + |Cipher.Mean.value g|) := by
  have h := rem_sq g.S g.W g.D g.N g.q g.L g.A (fun _ _ _ _ _ _ => 1) g.z g.k 1
    (fun _ _ _ _ => by norm_num)
  rw [Nat.cast_one, one_pow, one_mul, g.linear_balance] at h
  let D := diagonal g.S g.W g.D g.N g.q g.L g.A g.z g.k
  have hx := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs] at hx
  rw [show D - g.linearPrivate = D -
      (Public.Mean.value g + g.linearPrivate + Cipher.Mean.value g) +
      (Public.Mean.value g + Cipher.Mean.value g) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx (abs_add_le _ _))

end Run

section Original

variable {P : ℕ → Suite} {bits m q r h : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem linear_error (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    {A : Indexed.Family TrialRun.Memory} (fast : Indexed.Time TrialRun.memCode A) :
    Upper q (fun z k ↦ |actual S W m q r A z k - (original S W m q r A z k).linearPrivate|) := by
  have hd := p.size.height
  obtain ⟨ε,hε,control⟩ := mixed_small p hk fast hd (TrialTape.count_time p hd)
    (TrialTape.length_time p hd)
  have pub := Public.Mean.total_small p hk fast
  have cipher := Cipher.Mean.total_small p se fast
  obtain ⟨δ,hδ,tests⟩ := Upper.add pub cipher
  refine ⟨fun z => NNReal.sqrt (ε z) + δ z,hε.sqrt.add hδ,?_⟩
  intro z k lo hi
  rw [NNReal.coe_add,Real.coe_sqrt]
  exact (original S W m q r A z k).linear_bound.trans
    (add_le_add (Real.sqrt_le_sqrt (control z k lo hi)) (tests z k lo hi))

end Original

#print axioms Run.mean_fixed
#print axioms Run.separate_key
#print axioms Run.linear_balance
#print axioms Run.linear_bound
#print axioms linear_error

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired
