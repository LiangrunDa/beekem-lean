module

public import Proofs.BeeKEM.Security.PhaseCostPruneSampling

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling

open IdealSecret MeasureTheory Batch.Path
open Learning.Meter (Primitive Fair FairSources)
open Cost (Tick)

variable {P : Nat → Suite} {bits : Nat → Nat}

open Oracle.RandomBits
open scoped ENNReal

namespace Setup

variable (A : Setup P bits)

abbrev Seeds (z : Nat) :=
  Bits (A.pairs z).length × Bits (bits z) × Bits (A.coins z).length

noncomputable def seedLaw (z : Nat) : Measure (A.Seeds z) :=
  (uniform (A.pairs z).length).prod ((uniform (bits z)).prod (uniform (A.coins z).length))

def sample (z : Nat) (x : A.Seeds z) : Batch.Pair (P z) × (P z).DK × (P z).Coins :=
  (((A.pairs z).run x.1).value,(A.key z).symm x.2.1,((A.coins z).run x.2.2).value)

def failure (z : Nat) (x : A.Seeds z) : Bool :=
  let a := A.sample z x
  let ct := (P z).enc a.2.1 a.1.2 a.2.2
  decide (((P z).dec a.2.1 ct).map (A.e z) ≠ some (A.e z a.1.2))

theorem failure_iff (z : Nat) (x : A.Seeds z) :
    A.failure z x = true ↔
      (P z).dec ((A.key z).symm x.2.1)
        ((P z).enc ((A.key z).symm x.2.1) ((A.pairs z).run x.1).value.2
          ((A.coins z).run x.2.2).value) ≠ some ((A.pairs z).run x.1).value.2 := by
  let a := A.sample z x
  change decide (((P z).dec a.2.1 ((P z).enc a.2.1 a.1.2 a.2.2)).map (A.e z) ≠
    some (A.e z a.1.2)) = true ↔
    (P z).dec a.2.1 ((P z).enc a.2.1 a.1.2 a.2.2) ≠ some a.1.2
  cases (P z).dec a.2.1 ((P z).enc a.2.1 a.1.2 a.2.2) <;> simp

noncomputable def error (z : Nat) : ℝ≥0∞ :=
  A.seedLaw z {x | A.failure z x = true}

theorem perfect (ok : ∀ z x, A.failure z x = false) : Negligible A.error := by
  have eq : A.error = fun _ ↦ 0 := funext fun z ↦ by simp [error,ok]
  exact eq.symm ▸ Negligible.zero

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem sample_law (z : Nat) :
    MeasurePreserving (A.sample z) (A.seedLaw z)
      ((A.S z).pairs.prod ((A.S z).keys.prod (A.S z).coins)) :=
  (exact_distribution (A.pairs z)).prod
    ((exact_distribution (A.keys z)).prod (exact_distribution (A.coins z)))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem error_eq (z : Nat) : A.error z = RoundTrip.independentError (A.S z) := by
  rw [error,RoundTrip.independentError,←(A.sample_law z).measure_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply congrArg
  ext x
  exact A.failure_iff z x

theorem correct (small : Negligible A.error) :
    Negligible (fun z ↦ RoundTrip.independentError (A.S z)) := by
  simpa only [funext A.error_eq] using small

end Setup

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling
