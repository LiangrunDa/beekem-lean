module

public import Proofs.BeeKEM.Security.CommonPackFan
public import Proofs.BeeKEM.Security.PhaseByKeyAverage
public import Proofs.BeeKEM.Security.PhaseAutoBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h N B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Phase.Auto (Budget)
variable {d : Nat → Nat}

variable (J : Cuts q N) (U : Tagged P bits m q h N B)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

theorem averageError_nonneg (z k : Nat) : 0 ≤ averageError J U hh K e S f A z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)

theorem averageScored_nonneg (z k : Nat) : 0 ≤ averageScored J U hh K e S f A z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)

theorem averageMiss_nonneg (z k : Nat) : 0 ≤ averageMiss J U hh K e S f A z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)

theorem averageScored_le_miss (z k : Nat) :
    averageScored J U hh K e S f A z k ≤ averageMiss J U hh K e S f A z k :=
  Common.Sample.mean_le fun r ↦ Pack.Profile.scored_le (Pack.Keyed.Policy.profile (U z k r)) k _ _ _ _

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem averageScored_le (z k : Nat) :
    averageScored J U hh K e S f A z k ≤ averageError J U hh K e S f A z k :=
  Common.Sample.mean_le fun r ↦ Pack.Profile.scored_error (Pack.Keyed.Policy.profile (U z k r)) (f z) _ (S z) k _

theorem stage_le (cost : Budget J A d) (z k : Nat) (r : Seed (bits z) (N z) (q z+1)) :
    stageError J U hh K e S f A z k r ≤
      (2 : ℝ)^(d z) * stageScored J U hh K e S f A z k r := by
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
  exact Pack.Profile.fan (Pack.Keyed.Policy.profile (U z k r)) (f z) _ (S z) k _
    (Filter.Eventually.of_forall fun x ↦ (cost.staged z k r (Derived.tags x)).branching)

theorem average_le (cost : Budget J A d) (z k : Nat) :
    averageError J U hh K e S f A z k ≤ (2 : ℝ)^(d z) * averageScored J U hh K e S f A z k := by
  unfold averageError averageScored mean
  rw [← mul_div_assoc,Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum
    (fun r _ ↦ stage_le J U hh K e S f A cost z k r)) (Nat.cast_nonneg _)

variable {J U hh K e S f A}

theorem RareScored.rare (ok : RareScored J U hh K e S f A)
    (log : Cover.Logarithmic d) (cost : Budget J A d) : RareError J U hh K e S f A := by
  refine (UniformSmall.mul_poly ok (Cover.log_iff.mp log)).mono fun z k _ ↦ ?_
  have le := average_le J U hh K e S f A cost z k
  rw [Residual.magnitude, Residual.magnitude,
    abs_of_nonneg (averageError_nonneg J U hh K e S f A z k),
    abs_of_nonneg (averageScored_nonneg J U hh K e S f A z k)]
  refine (ENNReal.ofReal_le_ofReal le).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    Nat.cast_pow,Nat.cast_ofNat]
  norm_num

end Proofs.BeeKEM.Security.Live.Phase.ByKey
