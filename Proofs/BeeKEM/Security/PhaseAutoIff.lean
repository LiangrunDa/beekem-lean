module

public import Proofs.BeeKEM.Security.PhaseAutoBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {X : Type} {P : Suite} {n m q h L : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem scoring_le_error (C : X → Menu m q L) (k : Nat)
    (mark : Starts P m q) (B : Observers P n m q X)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q) (S : Sources P Unit) :
    (law (draws S m q h) (uniform n)).real (scoring C k mark B D f A) ≤
      error C k mark B D f A S := by
  let E := {x | ¬ covered C (all m) k mark B D f A x}
  have sub : scoring C k mark B D f A ⊆ Prod.fst ⁻¹' E := fun ω miss ok ↦
    miss.2 (ok ω.2 miss.1)
  have fst : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  refine (measureReal_mono sub).trans_eq ?_
  exact fst.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common.Route.Adaptive
open Wide.Select.Lottery.Retry (mean)
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits m q h N L d : Nat → Nat}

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

theorem stageScored_le (z k : Nat) (r : Seed (bits z) (N z) (q z+1)) :
    stageScored J U hh K e S f A z k r ≤ stageError J U hh K e S f A z k r :=
  Prefix.Auto.scoring_le_error _ _ _ _ _ _ _ _

theorem averageScored_le (z k : Nat) :
    averageScored J U hh K e S f A z k ≤ averageError J U hh K e S f A z k :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum
    (fun r _ ↦ stageScored_le J U hh K e S f A z k r)) (Nat.cast_nonneg _)

variable {J U hh K e S f A}

theorem RareError.scored (ok : RareError J U hh K e S f A) :
    RareScored J U hh K e S f A := by
  refine UniformSmall.mono ok fun z k _ ↦ ?_
  rw [Residual.magnitude, Residual.magnitude,
    abs_of_nonneg (averageScored_nonneg J U hh K e S f A z k),
    abs_of_nonneg (averageError_nonneg J U hh K e S f A z k)]
  exact ENNReal.ofReal_le_ofReal (averageScored_le J U hh K e S f A z k)

theorem rare_iff (log : Cover.Logarithmic d) (cost : Budget J A d) :
    RareError J U hh K e S f A ↔ RareScored J U hh K e S f A :=
  ⟨fun ok ↦ ok.scored, fun ok ↦ ok.rare log cost⟩

end Proofs.BeeKEM.Security.Live.Phase.Auto
