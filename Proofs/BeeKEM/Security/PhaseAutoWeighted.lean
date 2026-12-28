module

public import Proofs.BeeKEM.Security.PhaseAutoZero

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common.Route.Adaptive
open Wide.Select.Lottery.Retry (mean)
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits m q h N L : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (J : Cuts q N) (U : Tagged P X bits m q N L)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

noncomputable def riskAt (z k : Nat) (i : Fin (N z)) : ℝ :=
  ∫ r, stageError J U hh K e S f A z k (serial i r) ∂block (uniform (bits z)) (q z+1)

noncomputable def scoreAt (z k : Nat) (i : Fin (N z)) : ℝ :=
  ∫ r, mixedRate J U hh K e S f A z k i r ∂block (uniform (bits z)) (q z+1)

theorem scoreAt_nonneg (z k : Nat) (i : Fin (N z)) :
    0 ≤ scoreAt J U hh K e S f A z k i :=
  integral_nonneg fun _ ↦ measureReal_nonneg

theorem riskAt_le_one (z k : Nat) (i : Fin (N z)) :
    riskAt J U hh K e S f A z k i ≤ 1 := by
  let μ := block (uniform (bits z)) (q z+1)
  refine (integral_mono Integrable.of_finite (integrable_const (1 : ℝ) (μ := μ))
    (show ∀ r, stageError J U hh K e S f A z k (serial i r) ≤ 1 from
      fun _ ↦ measureReal_le_one)).trans_eq ?_
  simp [μ]

theorem risk_mean (z k : Nat) :
    averageError J U hh K e S f A z k = mean (riskAt J U hh K e S f A z k) := by
  have eq := mean_ticket (bits z) (N z) (q z+1)
    (fun j r ↦ stageError J U hh K e S f A z k (serial j r))
  simpa only [serial,Prod.mk.eta,Equiv.symm_apply_apply,averageError] using! eq

def ActiveBudget (d : ∀ z, Fin (N z) → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ i, 0 < scoreAt J U hh K e S f A z k i → ∀ t,
    ReadsWindow (A z t) ((J z).left i) ((J z).right i) (d z i)

noncomputable def weighted (d : ∀ z, Fin (N z) → Nat) (z k : Nat) : ℝ :=
  mean fun i ↦ min 1 ((2 : ℝ)^(d z i) * scoreAt J U hh K e S f A z k i)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem riskAt_le (z k : Nat) (i : Fin (N z)) {b : Nat}
    (cost : ∀ t, ReadsWindow (A z t) ((J z).left i) ((J z).right i) b) :
    riskAt J U hh K e S f A z k i ≤ (2 : ℝ)^b * scoreAt J U hh K e S f A z k i := by
  rw [riskAt,scoreAt,← integral_mixed,← integral_const_mul]
  refine integral_mono Integrable.of_finite Integrable.of_finite ?_
  intro r
  rw [← Nat.cast_ofNat (n := 2),← Nat.cast_pow]
  refine Prefix.Auto.error_le _ _ _ _ _ _ _ _ (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [stage,serial,Equiv.apply_symm_apply]
  exact ((cost (Derived.tags x)).transfer k (truncate (((J z).ord i).trans ((J z).le i)) r)).branching

variable {J U hh K e S f A} {d : ∀ z, Fin (N z) → Nat}

theorem ActiveBudget.local_bound (cost : ActiveBudget J U hh K e S f A d)
    (z k : Nat) (hk : 1 ≤ k) (i : Fin (N z)) :
    riskAt J U hh K e S f A z k i ≤
      (2 : ℝ)^(d z i) * scoreAt J U hh K e S f A z k i := by
  rcases (scoreAt_nonneg J U hh K e S f A z k i).eq_or_lt with zero | pos
  · have le := riskAt_le J U hh K e S f A z k i (Budget.full J A z i)
    rw [← zero,mul_zero] at le ⊢
    exact le
  exact riskAt_le J U hh K e S f A z k i (cost z k hk i pos)

theorem ActiveBudget.average (cost : ActiveBudget J U hh K e S f A d) (z k : Nat) (hk : 1 ≤ k) :
    averageError J U hh K e S f A z k ≤ weighted J U hh K e S f A d z k := by
  rw [risk_mean]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum
    (fun i _ ↦ le_min (riskAt_le_one J U hh K e S f A z k i)
      (cost.local_bound z k hk i))) (Nat.cast_nonneg _)

theorem RareError.of_weighted (cost : ActiveBudget J U hh K e S f A d)
    (rare : UniformSmall (Residual.magnitude (weighted J U hh K e S f A d))) :
    RareError J U hh K e S f A := by
  refine UniformSmall.mono rare fun z k hk ↦ ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg (averageError_nonneg J U hh K e S f A z k)]
  exact (cost.average z k hk).trans (le_abs_self _)

theorem RareScored.active {b : Nat → Nat} (ok : RareScored J U hh K e S f A)
    (log : Cover.Logarithmic b) (cost : ActiveBudget J U hh K e S f A (fun z _ ↦ b z)) :
    RareError J U hh K e S f A := by
  refine (UniformSmall.mul_poly ok (Cover.log_iff.mp log)).mono fun z k hk ↦ ?_
  rw [Residual.magnitude, Residual.magnitude,
    abs_of_nonneg (averageError_nonneg J U hh K e S f A z k),
    abs_of_nonneg (averageScored_nonneg J U hh K e S f A z k)]
  have le : averageError J U hh K e S f A z k ≤
      (2 : ℝ)^(b z) * averageScored J U hh K e S f A z k := by
    rw [risk_mean,averageScored_eq]
    unfold mean
    rw [← mul_div_assoc,Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum
      (fun i _ ↦ cost.local_bound z k hk i)) (Nat.cast_nonneg _)
  refine (ENNReal.ofReal_le_ofReal le).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    Nat.cast_pow,Nat.cast_ofNat]
  norm_num

end Proofs.BeeKEM.Security.Live.Phase.Auto
