module

public import Proofs.BeeKEM.Correctness
public import Mathlib.MeasureTheory.Measure.Basic

@[expose] public section

namespace Proofs.BeeKEM

open MeasureTheory
open scoped ENNReal

variable {P : Suite} {U : Type} [DecidableEq U]

structure Sample (U : Type) [DecidableEq U] (P : Suite) where
  net : Network U P
  keys : Keys P
  ops : Nat → Action U P
  seen : View
  closed : net.dag.Closed seen
  honest : net.Honest keys ops seen

namespace Sample

def calls (w : Sample U P) : List (Trial P) := w.net.trials w.keys w.ops w.seen

def Correct (w : Sample U P) : Prop := w.net.Correct w.keys w.ops w.seen

def ErrorAt (w : Sample U P) (j : Nat) : Prop :=
  ∃ e, w.calls[j]? = some e ∧ ¬ e.ok

theorem locate {w : Sample U P} (bad : ¬ w.Correct) :
    ∃ j < w.calls.length, w.ErrorAt j := by
  by_contra! h
  apply bad
  apply Network.correctness w.closed w.honest
  apply Network.ok_iff.mpr
  intro e he
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp (show e ∈ w.calls from he)
  by_contra err
  exact h j hj ⟨e, (List.getElem?_eq_getElem hj).trans (congrArg some eq), err⟩

theorem failure_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (run : Ω → Sample U P) (q : Nat) (ε : ℝ≥0∞)
    (budget : ∀ ω, (run ω).calls.length ≤ q)
    (se : ∀ j < q, μ {ω | (run ω).ErrorAt j} ≤ ε) :
    μ {ω | ¬ (run ω).Correct} ≤ q * ε := by
  let bad := fun j ↦ {ω | (run ω).ErrorAt j}
  have sub : {ω | ¬ (run ω).Correct} ⊆ ⋃ j ∈ Finset.range q, bad j := by
    intro ω hw
    obtain ⟨j, hj, he⟩ := locate (w := run ω) hw
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (hj.trans_le (budget ω)), he⟩
  calc
    μ {ω | ¬ (run ω).Correct} ≤ μ (⋃ j ∈ Finset.range q, bad j) := measure_mono sub
    _ ≤ ∑ j ∈ Finset.range q, μ (bad j) := measure_biUnion_finset_le _ bad
    _ ≤ ∑ _j ∈ Finset.range q, ε :=
      Finset.sum_le_sum fun j hj ↦ se j (Finset.mem_range.mp hj)
    _ = q * ε := by simp [nsmul_eq_mul]

end Sample

def Negligible (p : Nat → ℝ≥0∞) : Prop :=
  ∀ d : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, (n : ℝ≥0∞) ^ d * p n ≤ 1

theorem negligible_of_polynomial {p ε : Nat → ℝ≥0∞} {q : Nat → Nat}
    (bound : ∀ n, p n ≤ q n * ε n) (poly : ∃ c n₀ : Nat, ∀ n ≥ n₀, q n ≤ n ^ c)
    (small : Negligible ε) : Negligible p := by
  obtain ⟨c, l, hp⟩ := poly
  intro d
  obtain ⟨m, hm⟩ := small (d+c)
  refine ⟨max l m, fun n hn ↦ ?_⟩
  obtain ⟨hl, hmn⟩ := max_le_iff.mp hn
  have hq : (q n : ℝ≥0∞) ≤ (n : ℝ≥0∞) ^ c := by exact_mod_cast hp n hl
  calc
    (n : ℝ≥0∞) ^ d * p n ≤ (n : ℝ≥0∞) ^ d * ((q n : ℝ≥0∞) * ε n) :=
      mul_le_mul_right (bound n) _
    _ ≤ (n : ℝ≥0∞) ^ d * ((n : ℝ≥0∞) ^ c * ε n) :=
      mul_le_mul_right (mul_le_mul_left hq _) _
    _ = (n : ℝ≥0∞) ^ (d+c) * ε n := by rw [pow_add, mul_assoc]
    _ ≤ 1 := hm n hmn

theorem failure_negligible {Ω : Nat → Type*} [∀ n, MeasurableSpace (Ω n)]
    {S : Nat → Suite} (μ : ∀ n, Measure (Ω n)) (run : ∀ n, Ω n → Sample U (S n))
    (q : Nat → Nat) (ε : Nat → ℝ≥0∞)
    (budget : ∀ n ω, (run n ω).calls.length ≤ q n)
    (se : ∀ n j, j < q n → μ n {ω | (run n ω).ErrorAt j} ≤ ε n)
    (poly : ∃ c n₀ : Nat, ∀ n ≥ n₀, q n ≤ n ^ c) (small : Negligible ε) :
    Negligible (fun n ↦ μ n {ω | ¬ (run n ω).Correct}) :=
  negligible_of_polynomial (fun n ↦ Sample.failure_bound (μ n) (run n) (q n) (ε n)
    (budget n) (se n)) poly small

end Proofs.BeeKEM
