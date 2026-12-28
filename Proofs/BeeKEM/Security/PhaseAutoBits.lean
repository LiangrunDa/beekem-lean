module

public import Proofs.BeeKEM.Security.PhaseAutoError
public import Proofs.BeeKEM.Security.PhaseBitsWindow
public import Proofs.BeeKEM.Security.CoverFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common.Route.Adaptive
open Wide.Select.Lottery.Retry (mean)
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits m q h N L d c : Nat → Nat}
    {J : Cuts q N} {A : Derived.Actors P bits m q}

def Budget (J : Cuts q N) (A : Derived.Actors P bits m q) (d : Nat → Nat) : Prop :=
  ∀ z i t, ReadsWindow (A z t) ((J z).left i) ((J z).right i) (d z)

theorem Budget.total (J : Cuts q N) (ok : ∀ z t, Public.ReadsBits (A z t) (d z)) :
    Budget J A d := fun z _ t ↦ ReadsWindow.of_total _ _ (ok z t)

theorem Budget.each (ok : ∀ z t, ReadsEach (A z t) (c z))
    (room : ∀ z i, ((J z).right i - (J z).left i) * c z ≤ d z) : Budget J A d :=
  fun z i t ↦ ((ok z t).between _ _).increase (room z i)

theorem Budget.single (ok : ∀ z t, ReadsEach (A z t) (d z)) :
    Budget (fun z ↦ Partition.singles (q z)) A d :=
  each ok (fun _ _ ↦ by simp [Partition.right,Partition.left,Partition.singles])

theorem Budget.indexed (fee : Nat → Nat → Nat)
    (ok : ∀ z i t, ReadsIndexed (A z t) ((J z).left i) ((J z).right i) (fee z))
    (room : ∀ z i, ∑ j ∈ Finset.Ico ((J z).left i) ((J z).right i), fee z j ≤ d z) :
    Budget J A d :=
  fun z i t ↦ (ok z i t).window.increase (room z i)

theorem Budget.staged (ok : Budget J A d) (z k : Nat) (r : Seed (bits z) (N z) (q z+1))
    (t : Common.Route.Tags (P z) (q z)) :
    Public.ReadsBits (stage (J z) k r (A z t)) (d z) :=
  (ok z (ticket (bits z) (N z) (q z+1) r).1 t).transfer k _

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (J : Cuts q N) (U : Tagged P X bits m q N L)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

theorem stage_le (cost : Budget J A d) (z k : Nat) (r : Seed (bits z) (N z) (q z+1)) :
    stageError J U hh K e S f A z k r ≤
      (2 : ℝ)^(d z) * stageScored J U hh K e S f A z k r := by
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
  exact Prefix.Auto.error_le _ _ _ _ _ _ _ _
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

end Proofs.BeeKEM.Security.Live.Phase.Auto
