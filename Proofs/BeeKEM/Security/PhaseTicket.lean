module

public import Proofs.BeeKEM.Security.PhaseTape
public import Proofs.BeeKEM.Security.RetryGenerator
public import Proofs.BeeKEM.Security.RetryMeasure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret Wide.Select.Lottery.Retry
open scoped ENNReal

def ticket (n N Q : Nat) : Fin (N * 2^(n*Q)) ≃ Fin N × (Fin Q → Bits n) :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    ((bits (n*Q)).trans ((Equiv.arrowCongr
      (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin n) (Fin Q)))
      (Equiv.refl Bool)).trans (Equiv.curry (Fin Q) (Fin n) Bool))))

theorem ticket_first (n N Q : Nat) (s : Fin (N * 2^(n*Q))) :
    (ticket n N Q s).1 = (finProdFinEquiv.symm s : Fin N × Fin (2^(n*Q))).1 := rfl

theorem ticket_bit (n N Q : Nat) (s : Fin (N * 2^(n*Q))) (i : Fin Q) (j : Fin n) :
    (ticket n N Q s).2 i j =
      bits (n*Q) (finProdFinEquiv.symm s : Fin N × Fin (2^(n*Q))).2
        (finProdFinEquiv (j,i)) := rfl

theorem block_real {n Q : Nat} (x : Fin Q → Bits n) :
    (block (uniform n) Q).real {x} = (2^(n*Q) : ℝ)⁻¹ := by
  simp only [measureReal_def,block,Measure.pi_singleton,uniform_singleton,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_div,inv_pow,
    ← pow_mul,ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_ofNat]

theorem integral_block (n Q : Nat) (f : (Fin Q → Bits n) → ℝ) :
    ∫ x, f x ∂block (uniform n) Q = (∑ x, f x) / 2^(n*Q) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [block_real,smul_eq_mul,← Finset.mul_sum,div_eq_inv_mul]

theorem mean_ticket (n N Q : Nat) (p : Fin N → (Fin Q → Bits n) → ℝ) :
    mean (fun d ↦ p (ticket n N Q d).1 (ticket n N Q d).2) =
      mean (fun i ↦ ∫ x, p i x ∂block (uniform n) Q) := by
  unfold mean
  rw [Equiv.sum_comp (ticket n N Q) (fun z ↦ p z.1 z.2), Fintype.sum_prod_type' p]
  simp only [integral_block,← Finset.sum_div,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Proofs.BeeKEM.Security.Live.Phase
