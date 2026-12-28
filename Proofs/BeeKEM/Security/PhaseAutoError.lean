module

public import Proofs.BeeKEM.Security.PhaseScheme
public import Proofs.BeeKEM.Security.CommonAutoFan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common.Route.Adaptive
open Wide.Select.Lottery.Retry (mean)

variable {X : Nat → Type} {P : Nat → Suite} {bits m q h N L : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (J : Cuts q N) (U : Tagged P X bits m q N L)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

local notation "G" => fun z ↦ generate (m z) (q z) (h z) (hh z) (K z) (e z)

noncomputable def stageError (z k : Nat) (r : Seed (bits z) (N z) (q z+1)) : ℝ :=
  Prefix.Auto.error (U.menu z k r) k (U.initial z k r) (U.look z k r) (G z) (f z)
    (fun t ↦ stage (J z) k r (A z t)) (S z)

noncomputable def stageScored (z k : Nat) (r : Seed (bits z) (N z) (q z+1)) : ℝ :=
  (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
    (Prefix.Auto.scoring (U.menu z k r) k (U.initial z k r) (U.look z k r) (G z) (f z)
      (fun t ↦ stage (J z) k r (A z t)))

noncomputable def averageError (z k : Nat) : ℝ := mean (stageError J U hh K e S f A z k)

noncomputable def averageScored (z k : Nat) : ℝ := mean (stageScored J U hh K e S f A z k)

def RareError : Prop :=
  UniformSmall (Residual.magnitude (averageError J U hh K e S f A))

def RareScored : Prop :=
  UniformSmall (Residual.magnitude (averageScored J U hh K e S f A))

theorem stageError_nonneg (z k : Nat) (r : Seed (bits z) (N z) (q z+1)) :
    0 ≤ stageError J U hh K e S f A z k r := measureReal_nonneg

theorem stageScored_nonneg (z k : Nat) (r : Seed (bits z) (N z) (q z+1)) :
    0 ≤ stageScored J U hh K e S f A z k r := measureReal_nonneg

theorem averageError_nonneg (z k : Nat) : 0 ≤ averageError J U hh K e S f A z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)

theorem averageScored_nonneg (z k : Nat) : 0 ≤ averageScored J U hh K e S f A z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)

theorem checked (ok : ∀ z k, 1 ≤ k → ∀ r,
    Prefix.Auto.Checked (U.menu z k r) (Wide.Select.Common.all (m z)) k
      (U.initial z k r) (U.look z k r) (G z) (f z)
      (fun t ↦ stage (J z) k r (A z t)) (S z)) :
    RareError J U hh K e S f A := by
  refine ⟨_,Negligible.zero,fun z k hk ↦ ?_⟩
  have zero (r) : stageError J U hh K e S f A z k r = 0 :=
    (Prefix.Auto.error_zero _ _ _ _ _ _ _ _).mpr (ok z k hk r)
  simp [Residual.magnitude,averageError,mean,zero]

end Proofs.BeeKEM.Security.Live.Phase.Auto
