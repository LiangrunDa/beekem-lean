module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingError

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling

open IdealSecret MeasureTheory Batch.Path
open Learning.Meter (Primitive Fair FairSources)
open Cost (Tick)

variable {P : Nat → Suite} {bits : Nat → Nat}

open scoped ENNReal

namespace Setup

variable (A : Setup P bits)

def inputBits (z : Nat) : Nat :=
  (A.pairs z).length + (bits z + (A.coins z).length)

def failures (z : Nat) : Nat :=
  (Finset.univ.filter fun x : A.Seeds z ↦ A.failure z x = true).card

private theorem mul_uniform (a b : Nat) :
    1 / (2 : ℝ≥0∞) ^ a * (1 / 2 ^ b) = 1 / 2 ^ (a + b) := by
  simp only [one_div,pow_add]
  rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inr (by positivity))]

theorem atom (z : Nat) (x : A.Seeds z) :
    A.seedLaw z {x} = 1 / 2 ^ A.inputBits z := by
  rcases x with ⟨u,v,w⟩
  rw [← Set.singleton_prod_singleton,← Set.singleton_prod_singleton,seedLaw,
    Measure.prod_prod,Measure.prod_prod,uniform_singleton,uniform_singleton,
    uniform_singleton,mul_uniform (bits z),mul_uniform]
  rfl

theorem fraction (z : Nat) : A.error z = (A.failures z : ℝ≥0∞) / 2 ^ A.inputBits z := by
  let bad := Finset.univ.filter fun x : A.Seeds z ↦ A.failure z x = true
  have eq : {x | A.failure z x = true} = (bad : Set (A.Seeds z)) := by
    ext x
    simp [bad]
  rw [error,eq,← sum_measure_singleton]
  simp only [atom,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]
  rfl

theorem fraction_iff : Negligible A.error ↔
    Negligible (fun z ↦ (A.failures z : ℝ≥0∞) / 2 ^ A.inputBits z) := by
  rw [funext A.fraction]

end Setup

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling
