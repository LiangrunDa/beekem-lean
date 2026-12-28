module

public import Proofs.BeeKEM.Security.CostRepeatOpenLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat.Open

open Live MeasureTheory IdealSecret Batch.Path
open _root_.Proofs.BeeKEM.Security.Live.Repeated
open scoped ENNReal

abbrev Gates (q : Nat → Nat) := ∀ z, Nat → Active (q z)

variable {P : Nat → Suite} {bits q : Nat → Nat}
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK) (A : Players Bool P bits)
    (active : Gates q) (unit : Nat → Nat)

def plans : ProgramFamily P bits q :=
  fun z k ↦ permittedPrograms (e z) (fill z) (A z) k (active z k)

def Timed : Prop :=
  ∃ bound, PolyBound bound ∧ ∀ z k,
    Within (e z) (fill z) (A z) k (active z k) (unit z) (bound z)

theorem timed (poly : PolyBound q) (hu : PolyBound unit)
    (queries : ∀ z, Game.QueryBound (A z) (q z+1)) : Timed e fill A active unit :=
  ⟨_, (steps_poly poly).mul hu, fun z k ↦
    within (e z) (fill z) (A z) k (active z k) (queries z) (unit z)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

def Small : Prop :=
  UniformSmall (fun z k ↦ ENNReal.ofReal
    |diff (probH (S z) (e z) (fill z) (A z) k (active z k))|) ∧
  UniformSmall (fun z k ↦ ENNReal.ofReal
    |diff (probE (S z) (e z) (fill z) (A z) k (active z k))|) ∧
  UniformSmall (fun z k ↦ ENNReal.ofReal
    |diff (probOut (S z) (e z) (fill z) (A z) k (active z k))|)

theorem tests_iff : Small e fill A active S ↔ Tests S q (plans e fill A active) := by
  simp only [Small, Tests, plans, diff, hk_law, se_law, output_law]

variable {S e fill A unit active} {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞}

theorem confidential (v : Dual.Consistent K S) (poly : PolyBound q)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1))
    (scope : ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (q z), Covered (K z) (e z) k (A z) (active z k) x)
    (tests : Small e fill A active S) :
    (protocol K e S q).experiment.Indistinguishable A :=
  Repeated.confidential v poly queries
    (fun z k hk ↦ open_realizes (v z) (fill z) (scope z k hk)) ((tests_iff _ _ _ _ _).mp tests)

variable {tail : ∀ z, Fork.Tail (P z) (bits z)}

theorem correct (v : Dual.Consistent K S) (poly : PolyBound q) (fixed : Dual.Fixed S ε)
    (small : Negligible ε) (policy : ∀ z, Series.PolicyOpen (tail z))
    (queries : ∀ z, Game.QueryBound (Series.player (tail z)) (q z + 1)) :
    let A := fun z ↦ Series.player (tail z)
    let D := protocol K e S q
    (D.runs A).Correct D.experiment.law := by
  have p := (poly.add (PolyBound.const 1)).mul (poly.add (PolyBound.const 4))
  refine ⟨inferInstance, (protocol K e S q).observable_runs _, _, small.mul_poly p, ?_⟩
  intro z k _ b
  refine le_trans (measure_mono ?_)
    (open_failure (v z) (e z) (fixed z) (policy z) (queries z) k (fun _ ↦ b))
  exact fun _ bad ↦ Or.inl bad

theorem main (v : Dual.Consistent K S) (poly : PolyBound q) (hu : PolyBound unit)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (policy : ∀ z, Series.PolicyOpen (tail z))
    (queries : ∀ z, Game.QueryBound (Series.player (tail z)) (q z + 1))
    (scope : ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (q z),
      Covered (K z) (e z) k (Series.player (tail z)) (active z k) x)
    (tests : Small e fill (fun z ↦ Series.player (tail z)) active S) :
    let A := fun z ↦ Series.player (tail z)
    let D := protocol K e S q
    Timed e fill A active unit ∧ D.experiment.Indistinguishable A ∧
      (D.runs A).Correct D.experiment.law :=
  ⟨timed e fill _ active unit poly hu queries, confidential v poly queries scope tests,
    correct v poly fixed small policy queries⟩

end Proofs.BeeKEM.Security.Cost.Repeat.Open
