module

public import Proofs.BeeKEM.Security.CostRepeatGuardLaw
public import Proofs.BeeKEM.Security.GuardFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat.Guard

open Live MeasureTheory IdealSecret Batch.Path
open _root_.Proofs.BeeKEM.Security.Live.Repeated
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat} (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Players Bool P bits) (q unit : Nat → Nat)

def Timed : Prop :=
  ∃ bound, PolyBound bound ∧ ∀ z k, Within (e z) (fill z) (A z) k (q z) (unit z) (bound z)

variable {e fill A q unit}

theorem timed (poly : PolyBound q) (hu : PolyBound unit)
    (queries : ∀ z, Game.QueryBound (A z) (q z+1)) : Timed e fill A q unit :=
  ⟨_, (steps_poly poly).mul hu, fun z k ↦ within (e z) (fill z) (A z) k (queries z) (unit z)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

def Small (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK)
    (A : Players Bool P bits) (q : Nat → Nat) : Prop :=
  UniformSmall (fun z k ↦ ENNReal.ofReal |diff (probH (S z) (e z) (fill z) (A z) k (q z))|) ∧
  UniformSmall (fun z k ↦ ENNReal.ofReal |diff (probE (S z) (e z) (fill z) (A z) k (q z))|) ∧
  UniformSmall (fun z k ↦ ENNReal.ofReal |diff (probOut (S z) (e z) (fill z) (A z) k (q z))|)

variable (e fill A q) in
theorem tests_iff :
    Small S e fill A q ↔ Repeated.Guard.Tests S q (Repeated.Guard.family e q fill A) := by
  simp only [Small, Repeated.Guard.Tests, Repeated.Guard.family, diff, hk_law, se_law, output_law]

variable {S} {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞}
    {tail : ∀ z, Fork.Tail (P z) (bits z)}

theorem main_ready (v : Dual.Consistent K S) (poly : PolyBound q) (hu : PolyBound unit)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (ok : ∀ z, Series.PolicyOpen (tail z))
    (queries : ∀ z, Game.QueryBound (Series.player (tail z)) (q z + 1))
    (prior : ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (q z),
      Repeated.Guard.Ready (K z) (e z) k (tail z) x)
    (tests : Small S e fill (fun z ↦ Series.player (tail z)) q) :
    let A := fun z ↦ Series.player (tail z)
    let D := protocol K e S q
    Timed e fill A q unit ∧ D.experiment.Indistinguishable A ∧
      (D.runs A).Correct D.experiment.law :=
  ⟨timed poly hu queries, Repeated.Guard.main_ready v poly fixed small ok queries prior
    ((tests_iff _ _ _ _ _).mp tests)⟩

theorem main (v : Dual.Consistent K S) (poly : PolyBound q) (hu : PolyBound unit)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (ok : ∀ z, Series.PolicyOpen (tail z))
    (queries : ∀ z, Game.QueryBound (Series.player (tail z)) (q z + 1))
    (cover : ∀ z u, Series.CoveredQueries u (tail z))
    (tests : Small S e fill (fun z ↦ Series.player (tail z)) q) :
    let A := fun z ↦ Series.player (tail z)
    let D := protocol K e S q
    Timed e fill A q unit ∧ D.experiment.Indistinguishable A ∧
      (D.runs A).Correct D.experiment.law :=
  ⟨timed poly hu queries, Repeated.Guard.main v poly fixed small ok queries cover
    ((tests_iff _ _ _ _ _).mp tests)⟩

end Proofs.BeeKEM.Security.Cost.Repeat.Guard
