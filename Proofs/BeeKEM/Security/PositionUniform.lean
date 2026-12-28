module

public import Proofs.BeeKEM.Security.PositionFinite
public import Proofs.BeeKEM.Security.PlanB

@[expose] public section

namespace Proofs.BeeKEM.Security.Position

open MeasureTheory Finset SingleChallenge IdealSecret
open scoped ENNReal

variable {Ω K T : Type}

noncomputable def draw (q : Nat) : Measure Nat :=
  Measure.uniformOfFinset (range (max q 1))

instance (q : Nat) : IsProbabilityMeasure (draw q) := by
  have pos : max q 1 ≠ 0 := by omega
  constructor
  rw [draw, Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self, pos]

def trial (D : Ω → ReadTree K T) (P : T → Prop) (q : Nat) (b : Bool) :
    Set (Nat × (Ω × Prefix K q) × K) := {z | z.1 < q ∧ z.2 ∈ single D P q z.1 b}

variable [MeasurableSpace Ω] [MeasurableSpace K] (μ : Measure Ω) (ν : Measure K)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (D : Ω → ReadTree K T)
  (P : T → Prop) (q : Nat)

noncomputable def prob (b : Bool) : ℝ :=
  ((draw q).prod (finiteLaw μ ν q)).real (trial D P q b)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem prob_zero (b : Bool) : prob μ ν D P 0 b = 0 := by
  rw [prob, show trial D P 0 b = ∅ by ext; simp [trial], measureReal_empty]

variable [Countable Ω] [Countable K] [MeasurableSingletonClass Ω] [MeasurableSingletonClass K]

theorem multiply (b : Bool) :
    (q : ℝ) * prob μ ν D P q b =
      ∑ i ∈ range q, (law μ ν).real (event D P i b) := by
  by_cases h : q = 0
  · subst q; simp
  have nz : (q : ℝ) ≠ 0 := by positivity
  rw [prob, measureReal_def, Measure.prod_apply (Set.to_countable _).measurableSet, draw,
    max_eq_left (by omega : 1 ≤ q), Measure.uniformOfFinset, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, ← mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, card_range,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ← mul_assoc, mul_inv_cancel₀ nz, one_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [single_eq D P μ ν (mem_range.mp hi).le]
  simp only [Set.preimage, trial, Set.mem_ofPred_eq, mem_range.mp hi, true_and, measureReal_def]
  rfl

end Proofs.BeeKEM.Security.Position

namespace Proofs.BeeKEM.Security.Controller.Numbered

open MeasureTheory SingleChallenge IdealSecret Position

variable {U Ω S R : Type} [DecidableEq U] {P : Suite} {n q k : Nat}
    {D : Controller U Ω S R P n} {rank : S → Nat}
    {A : Game.Player U (Reply n R)} [MeasurableSpace Ω]
    [Countable Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem signed (num : D.Numbered rank) (queries : Game.QueryBound A q)
    (test : Transcript U → Prop) (k : Nat) :
    let law' := law μ (uniform n)
    let p := prob μ (uniform n) (D.tree A k) test q
    law'.real {ω | test (D.source.game.run A k (fun _ ↦ true) ω)} -
      law'.real {ω | test (D.source.game.run A k (fun _ ↦ false) ω)} =
      (q : ℝ) * (p true - p false) := by
  dsimp only
  rw [num.test_sum k μ queries test, mul_sub, multiply, multiply, Finset.sum_sub_distrib]

theorem identity (num : D.Numbered rank) (queries : Game.QueryBound A q) (k : Nat) :
    let p := prob μ (uniform n) (D.tree A k) (Game.Accept k true) q
    D.source.game.ki (law μ (uniform n)) A k = (q : ℝ) * |p true - p false| := by
  have eq := congrArg abs (num.signed μ queries (Game.Accept k true) k)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))] at eq
  exact eq

end Proofs.BeeKEM.Security.Controller.Numbered
