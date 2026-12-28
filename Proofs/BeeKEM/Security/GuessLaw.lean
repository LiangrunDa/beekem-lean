module

public import Proofs.BeeKEM.Security.Label
public import Proofs.BeeKEM.Security.MarkedSum

@[expose] public section

namespace Proofs.BeeKEM.Security.UpdateGuess

open MeasureTheory Finset SingleChallenge
open IdealSecret (Bits)
open scoped ENNReal

def sites (c m : Nat) : Finset (Nat × Nat) :=
  if c = 0 ∨ m = 0 then {(0, 0)} else range c ×ˢ range m

theorem sites_nonempty (c m : Nat) : (sites c m).Nonempty := by
  unfold sites
  split
  · exact singleton_nonempty _
  · exact ⟨(0, 0), by simp only [mem_product, mem_range]; omega⟩

noncomputable def draw (c m : Nat) : Measure (Nat × Nat) :=
  Measure.uniformOfFinset (sites c m)

instance draw_probability (c m : Nat) : IsProbabilityMeasure (draw c m) := by
  constructor
  rw [draw, Measure.uniformOfFinset_apply]
  have nz := (card_pos.mpr (sites_nonempty c m)).ne'
  simp [ENNReal.div_self, nz]

theorem draw_apply {i j c m : Nat} (hi : i < c) (hj : j < m) :
    (draw c m).real {(i,j)} = 1 / ((c*m : Nat) : ℝ) := by
  have live : ¬ (c = 0 ∨ m = 0) := by omega
  have mem : (i,j) ∈ sites c m := by simp [sites, live, hi, hj]
  rw [measureReal_def, draw, Measure.uniformOfFinset_apply_singleton_of_mem mem]
  simp [sites, live]

variable {U Ω S R : Type} {n : Nat} (D : Source U Ω S R (Bits n))

def trial (A : Game.Player U R) (c m k : Nat) (b : Bool) :
    Set ((Nat × Nat) × Coins Ω (Bits n)) :=
  {z | z.1.1 < c ∧ z.1.2 < m ∧ z.2 ∈ event D A c k z.1.1 z.1.2 b}

theorem trial_empty (A : Game.Player U R) (c m k : Nat) (b : Bool) (zero : c = 0 ∨ m = 0) :
    trial D A c m k b = ∅ := by
  rcases zero with rfl | rfl <;> simp [trial]

variable [MeasurableSpace Ω] (μ : Measure (Coins Ω (Bits n))) (A : Game.Player U R)

noncomputable def prob (c m k : Nat) (b : Bool) : ℝ :=
  ((draw c m).prod μ).real (trial D A c m k b)

theorem prob_zero (c m k : Nat) (b : Bool) (zero : c = 0 ∨ m = 0) :
    prob D μ A c m k b = 0 := by
  rw [prob, trial_empty D A c m k b zero, measureReal_empty]

variable [Countable Ω] [MeasurableSingletonClass Ω]

theorem measurable_trial (c m k : Nat) (b : Bool) : MeasurableSet (trial D A c m k b) := by
  have eq : trial D A c m k b = ⋃ p : Nat × Nat,
      {p} ×ˢ {ω | p.1 < c ∧ p.2 < m ∧ ω ∈ event D A c k p.1 p.2 b} := by
    ext z
    simp [trial]
  rw [eq]
  apply MeasurableSet.iUnion
  intro p
  refine (measurableSet_singleton p).prod ?_
  have he : MeasurableSet (event D A c k p.1 p.2 b) :=
    D.measurable_compiled A c k p.1 b (fun t ↦ Observe k p.1 p.2 t.trace)
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter he)

variable [IsFiniteMeasure μ]

theorem prob_eq (c m k : Nat) (b : Bool) :
    prob D μ A c m k b =
      (∑ i ∈ range c, ∑ j ∈ range m, μ.real (event D A c k i j b)) / ((c*m : Nat) : ℝ) := by
  by_cases zero : c = 0 ∨ m = 0
  · rw [prob_zero D μ A c m k b zero]
    rcases zero with rfl | rfl <;> simp
  rw [prob, measureReal_def, Measure.prod_apply (measurable_trial D A c m k b), draw,
    Measure.uniformOfFinset, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, ← mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), div_eq_mul_inv, mul_comm,
    sites, ite_eq_right zero, card_product, card_range, card_range, sum_product]
  congr 1
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  simp only [Set.preimage, trial, Set.mem_ofPred_eq, mem_range.mp hi, mem_range.mp hj,
    true_and, measureReal_def]
  rfl

theorem signed (c m k : Nat) :
    ((c*m : Nat) : ℝ) * (prob D μ A c m k true - prob D μ A c m k false) =
      ∑ i ∈ range c, ∑ j ∈ range m,
        (μ.real (event D A c k i j true) - μ.real (event D A c k i j false)) := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hm : m = 0
  · simp [hm]
  have nz : ((c*m : Nat) : ℝ) ≠ 0 := by positivity
  rw [prob_eq, prob_eq, ← sub_div, mul_div_cancel₀ _ nz]
  simp only [sum_sub_distrib]

end Proofs.BeeKEM.Security.UpdateGuess
