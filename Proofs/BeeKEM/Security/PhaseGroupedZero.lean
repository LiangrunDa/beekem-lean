module

public import Proofs.BeeKEM.Security.PhaseGroupedOriginal
public import Proofs.BeeKEM.Security.PhaseAutoZero

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Grouped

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
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Auto (Budget mixedRun mean_zero_iff block_zero_iff)

variable (J : Cuts q N) (U : Scheme bits m q N B)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

local notation "ν" => fun z ↦ law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))

theorem error_zero_iff_scored (z k : Nat) :
    averageError J U hh K e S f A z k = 0 ↔ averageScored J U hh K e S f A z k = 0 := by
  constructor
  · intro zero
    exact le_antisymm ((averageScored_le J U hh K e S f A z k).trans_eq zero)
      (averageScored_nonneg J U hh K e S f A z k)
  intro zero
  have le := average_le J U hh K e S f A (Budget.full J A) z k
  rw [zero,mul_zero] at le
  exact le_antisymm le (averageError_nonneg J U hh K e S f A z k)

theorem scored_zero_iff (z k : Nat) :
    averageScored J U hh K e S f A z k = 0 ↔ ∀ i r, ∀ᵐ ω ∂(ν z),
      Game.Accept k true (mixedRun J hh K e f A z k i ω) →
        provided J U hh K e f A z k i r ω := by
  rw [averageScored_eq]
  refine (mean_zero_iff (J z).positive ?_).trans ?_
  · exact fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg
  refine forall_congr' fun i ↦ ?_
  refine (block_zero_iff ?_).trans ?_
  · exact fun _ ↦ measureReal_nonneg
  refine forall_congr' fun r ↦ ?_
  rw [mixedRate,measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem]
  simp only [mixedMiss,Set.mem_ofPred_eq,not_and,not_not]

theorem checked_iff_original (z k : Nat) :
    (∀ d, stageError J U hh K e S f A z k d = 0) ↔
      ∀ i s, ∀ᵐ ω ∂(ν z), Game.Accept k true (mixedRun J hh K e f A z k i ω) →
        provided J U hh K e f A z k i s ω := by
  rw [← scored_zero_iff J U hh K e S f A z k, ← error_zero_iff_scored,
    averageError,mean_zero_iff (p := stageError J U hh K e S f A z k)
      ((J z).nonempty (bits z)) (fun _ ↦ measureReal_nonneg)]

variable {J U hh K e S f A}

theorem RareError.of_original
    (ok : ∀ z k, 1 ≤ k → ∀ i s, ∀ᵐ ω ∂(ν z),
      Game.Accept k true (mixedRun J hh K e f A z k i ω) →
        provided J U hh K e f A z k i s ω) :
    RareError J U hh K e S f A := by
  refine ⟨_, Negligible.zero, fun z k hk ↦ ?_⟩
  have zero := (error_zero_iff_scored J U hh K e S f A z k).mpr
    ((scored_zero_iff J U hh K e S f A z k).mpr (ok z k hk))
  simp [Residual.magnitude,zero]

end Proofs.BeeKEM.Security.Live.Phase.Grouped
