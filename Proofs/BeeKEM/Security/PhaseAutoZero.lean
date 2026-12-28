module

public import Proofs.BeeKEM.Security.PhaseAutoOriginal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common.Route.Adaptive
open Wide.Select.Lottery.Retry (mean)

theorem ReadsEach.full {U : Type} {P : Suite} {n : Nat} (A : Player U P n) :
    ReadsEach A n := by
  intro y
  induction A y with
  | stop => trivial
  | ask _ next ih =>
    refine ⟨fun _ _ z _ ↦ ⟨Finset.univ,by simp,?_⟩,ih⟩
    intro w eq
    rw [show w = z from funext fun j ↦ eq j (Finset.mem_univ j)]

namespace Auto

variable {X : Nat → Type} {P : Nat → Suite} {bits m q h N L : Nat → Nat}

theorem Budget.full (J : Cuts q N) (A : Derived.Actors P bits m q) :
    Budget J A (fun z ↦ (q z+1) * bits z) :=
  Budget.each (fun z t ↦ ReadsEach.full (A z t))
    (fun z i ↦ Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans ((J z).le i)))

theorem mean_zero_iff {u : Nat} (pos : 0 < u) {p : Fin u → ℝ} (nn : ∀ i, 0 ≤ p i) :
    mean p = 0 ↔ ∀ i, p i = 0 := by
  rw [mean,div_eq_zero_iff]
  simp only [Nat.cast_eq_zero, Nat.ne_of_gt pos, or_false,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn i), Finset.mem_univ,true_implies]

theorem block_zero_iff {n M : Nat} {p : (Fin M → Bits n) → ℝ} (nn : ∀ i, 0 ≤ p i) :
    (∫ i, p i ∂block (uniform n) M) = 0 ↔ ∀ i, p i = 0 := by
  rw [integral_block,div_eq_zero_iff]
  simp only [ne_of_gt (show 0 < (2 : ℝ) ^ (n*M) by positivity),or_false,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn i), Finset.mem_univ,true_implies]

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

local notation "G" => fun z ↦ generate (m z) (q z) (h z) (hh z) (K z) (e z)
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
    (∀ r, Prefix.Auto.Checked (U.menu z k r) (Common.all (m z)) k
      (U.initial z k r) (U.look z k r) (G z) (f z)
      (fun t ↦ stage (J z) k r (A z t)) (S z)) ↔
      ∀ i s, ∀ᵐ ω ∂(ν z), Game.Accept k true (mixedRun J hh K e f A z k i ω) →
        provided J U hh K e f A z k i s ω := by
  rw [← scored_zero_iff J U hh K e S f A z k, ← error_zero_iff_scored,
    averageError,mean_zero_iff ((J z).nonempty (bits z))
      (stageError_nonneg J U hh K e S f A z k)]
  exact forall_congr' fun r ↦ (Prefix.Auto.error_zero _ _ _ _ _ _ _ _).symm

variable {J U hh K e S f A}

theorem RareError.of_original
    (ok : ∀ z k, 1 ≤ k → ∀ i s, ∀ᵐ ω ∂(ν z),
      Game.Accept k true (mixedRun J hh K e f A z k i ω) →
        provided J U hh K e f A z k i s ω) :
    RareError J U hh K e S f A :=
  checked J U hh K e S f A fun z k hk ↦
    (checked_iff_original J U hh K e S f A z k).mpr (ok z k hk)

end Auto
end Proofs.BeeKEM.Security.Live.Phase
