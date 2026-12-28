module

public import Proofs.BeeKEM.Security.PhaseRepeatedSeries
public import Proofs.BeeKEM.Security.PhaseRepeatedCurve

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Series

open MeasureTheory Wide Wide.Select Wide.Select.Common Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {n l r d : Nat → Nat}

open SingleChallenge
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (positive n z))
    (S : ∀ z, Sources (P z) Unit)
    (l r d : Nat → Nat)

noncomputable def rawRate (z k : Nat) (choice : Bool) : ℝ :=
  let D := generate (people l z) (queries l r d z) (levels l r d z) (depth l r d z) (K z) (e z)
  D.controller.source.game.outputProb
    (law (draws (S z) (people l z) (queries l r d z) (levels l r d z)) (uniform (positive n z)))
    (family P n l r d z) k true (fun _ ↦ choice)

theorem raw_rate (z k : Nat) : rawRate K e S l r d z k false = curve (r z) (d z) k :=
  original_rate _ _ (Growing.All.distinct (l z)) k (r z) (d z)

theorem raw_gap :
    advantage (people l) (queries l r d) (levels l r d) (depth l r d) K e S
      (family P n l r d) =
    fun z k ↦ ENNReal.ofReal |rawRate K e S l r d z k true - curve (r z) (d z) k| := by
  funext z k
  rw [← raw_rate K e S l r d]
  rfl

variable (enc : ∀ z, (P z).DK → Bits (positive n z))
    (decode : ∀ z, Bits (positive n z) → (P z).SK)

noncomputable def flexRate (z k : Nat) (choice : Bool) : ℝ :=
  Derived.rate (depth l r d z) (K z) (e z) (enc z) (decode z) (S z) (tagged P n l r d z) k choice

theorem flex_rate (z k : Nat) : flexRate K e S l r d enc decode z k false = curve (r z) (d z) k :=
  ideal_rate _ _ _ (Growing.All.distinct (l z)) k (r z) (d z)

theorem flex_gap :
    Derived.advantage (people l) (queries l r d) (levels l r d) (depth l r d) K e S
      (tagged P n l r d) enc decode =
    fun z k ↦ ENNReal.ofReal |flexRate K e S l r d enc decode z k true - curve (r z) (d z) k| := by
  funext z k
  rw [← flex_rate K e S l r d enc decode]
  rfl

end Series
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
