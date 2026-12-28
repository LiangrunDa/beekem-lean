module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingError

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Setup

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Oracle.RandomBits
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat} (A : Setup P bits)

abbrev PairCoins (z : Nat) := Bits (A.pairs z).length

abbrev HonestCoins (z : Nat) :=
  A.PairCoins z × (A.PairCoins z × A.PairCoins z) × Bits (A.coins z).length

noncomputable def honestLaw (z : Nat) : Measure (A.HonestCoins z) :=
  let p := uniform (A.pairs z).length
  p.prod ((p.prod p).prod (uniform (A.coins z).length))

def actual (z : Nat) (s : A.HonestCoins z) :
    Batch.Pair (P z) × (Batch.Pair (P z) × (P z).PK) × (P z).Coins :=
  (((A.pairs z).run s.1).value,
    (((A.pairs z).run s.2.1.1).value,((A.pairs z).run s.2.1.2).value.1),
    ((A.coins z).run s.2.2).value)

def actualFailure (z : Nat) (s : A.HonestCoins z) : Bool :=
  let x := A.actual z s
  let k := (P z).share x.2.1.2 x.2.1.1.2
  let y := (P z).dec k ((P z).enc k x.1.2 x.2.2)
  decide (y.map (A.e z) ≠ some (A.e z x.1.2))

theorem actualFailure_iff (z : Nat) (s : A.HonestCoins z) :
    let x := A.actual z s
    A.actualFailure z s = true ↔
      ((P z).share x.2.1.2 x.2.1.1.2,x.2.2) ∈ badInputs (P z) x.1.2 := by
  let x := A.actual z s
  let k := (P z).share x.2.1.2 x.2.1.1.2
  change decide (((P z).dec k ((P z).enc k x.1.2 x.2.2)).map (A.e z) ≠
    some (A.e z x.1.2)) = true ↔ (P z).dec k ((P z).enc k x.1.2 x.2.2) ≠ some x.1.2
  cases (P z).dec k ((P z).enc k x.1.2 x.2.2) <;> simp

noncomputable def honestError (z : Nat) : ℝ≥0∞ :=
  A.honestLaw z {s | A.actualFailure z s = true}

theorem exact (yes : ∀ z s, A.actualFailure z s = false) : Negligible A.honestError := by
  have eq : A.honestError = fun _ ↦ 0 := funext fun z ↦ by simp [honestError,yes]
  rw [eq]
  exact Negligible.zero

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem actual_law (z : Nat) :
    MeasurePreserving (A.actual z) (A.honestLaw z)
      ((A.S z).pairs.prod (((A.S z).pairs.prod ((A.S z).pairs.map Prod.fst)).prod (A.S z).coins)) := by
  have p : MeasurePreserving Prod.fst (A.S z).pairs ((A.S z).pairs.map Prod.fst) :=
    ⟨measurable_fst,rfl⟩
  have k := exact_distribution (A.pairs z)
  exact k.prod ((k.prod (p.comp k)).prod (exact_distribution (A.coins z)))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

omit [∀ z, MeasurableSingletonClass (P z).DK] in
theorem honest_eq (z : Nat) : A.honestError z = RoundTrip.actualError (A.S z) := by
  have : Countable (P z).SK := (A.e z).injective.countable
  rw [honestError,RoundTrip.actualError,←(A.actual_law z).measure_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply congrArg
  ext s
  exact A.actualFailure_iff z s

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Setup
