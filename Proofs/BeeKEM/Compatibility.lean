module

public import Proofs.BeeKEM.CallBound
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace Proofs.BeeKEM

open MeasureTheory
open scoped ENNReal

variable {U : Type} [DecidableEq U] {P : Suite} {Ω : Type*} [MeasurableSpace Ω]

def badInputs (P : Suite) (m : P.SK) : Set (P.DK × P.Coins) :=
  {z | P.dec z.1 (P.enc z.1 m z.2) ≠ some m}

def FixedMessageCorrect (P : Suite) [MeasurableSpace (P.DK × P.Coins)]
    (ν : Measure (P.DK × P.Coins)) (ε : ℝ≥0∞) : Prop :=
  ∀ m, ν (badInputs P m) ≤ ε

namespace Sample

def callWith (run : Ω → Sample U P) (j : Nat) (m : P.SK) (b : Set (P.DK × P.Coins)) :
    Set Ω :=
  {ω | ∃ e, (run ω).calls[j]? = some e ∧ e.msg = m ∧ (e.key, e.coins) ∈ b}

variable [MeasurableSpace (P.DK × P.Coins)] {μ : Measure Ω} {ν : Measure (P.DK × P.Coins)}
  {run : Ω → Sample U P} {j : Nat} {ε : ℝ≥0∞}

structure UsesLaw (μ : Measure Ω) (run : Ω → Sample U P) (j : Nat)
    (ν : Measure (P.DK × P.Coins)) : Prop where
  measurable : ∀ m, MeasurableSet (callWith run j m Set.univ)
  distribution : ∀ m b, μ (callWith run j m b) = μ (callWith run j m Set.univ) * ν b

omit [MeasurableSpace Ω] [MeasurableSpace (P.DK × P.Coins)] in
theorem call_disjoint (run : Ω → Sample U P) (j : Nat) :
    Pairwise fun m n ↦ Disjoint (callWith run j m Set.univ) (callWith run j n Set.univ) := by
  intro m n ne
  apply Set.disjoint_left.mpr
  rintro ω ⟨e, he, rfl, _⟩ ⟨f, hf, rfl, _⟩
  exact ne (congrArg Trial.msg (Option.some.inj (he.symm.trans hf)))

omit [MeasurableSpace Ω] [MeasurableSpace (P.DK × P.Coins)] in
theorem error_eq (run : Ω → Sample U P) (j : Nat) :
    {ω | (run ω).ErrorAt j} = ⋃ m, callWith run j m (badInputs P m) := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨e, he, bad⟩
    exact ⟨e.msg, e, he, rfl, bad⟩
  · rintro ⟨_, e, he, rfl, bad⟩
    exact ⟨e, he, bad⟩

variable [Countable P.SK] [IsProbabilityMeasure μ]

theorem UsesLaw.error_le (law : UsesLaw μ run j ν) (se : FixedMessageCorrect P ν ε) :
    μ {ω | (run ω).ErrorAt j} ≤ ε := by
  have total : (∑' m, μ (callWith run j m Set.univ)) ≤ 1 := by
    rw [← measure_iUnion (call_disjoint run j) law.measurable]
    exact prob_le_one
  rw [error_eq]
  calc
    _ ≤ ∑' m, μ (callWith run j m (badInputs P m)) := measure_iUnion_le _
    _ ≤ ∑' m, μ (callWith run j m Set.univ) * ε := by
      apply tsum_le_tsum
      intro m
      exact (law.distribution m (badInputs P m)).trans_le (mul_le_mul_right (se m) _)
    _ ≤ ε := by
      rw [ENNReal.tsum_mul_right]
      exact (mul_le_mul_left total ε).trans_eq (one_mul _)

theorem compatible_failure_bound {m n : Nat} (budget : ∀ ω, (run ω).Within m n)
    (law : ∀ j < m * (2*n+1), UsesLaw μ run j ν) (se : FixedMessageCorrect P ν ε) :
    μ {ω | ¬ (run ω).Correct} ≤ (m : ℝ≥0∞) * (2*n+1) * ε :=
  operation_failure_bound μ run m n ε budget (fun j hj ↦ (law j hj).error_le se)

end Sample

end Proofs.BeeKEM
