module

public import Proofs.BeeKEM.Security.CostRepeatViewer

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat

open MeasureTheory Live.Repeated
open scoped ENNReal

abbrev Choice {q : Nat} (X : Slot q → Type) := Σ i, Bool × X i

variable {q : Nat} {X : Slot q → Type}

def choose (i : Slot q) (u : Bool) (x : X i) : Choice X := ⟨i, u, x⟩

variable [∀ i, MeasurableSpace (X i)] (ν : ∀ i : Slot q, Bool → Measure (X i))

noncomputable def mix : Measure (Choice X) :=
  (↑(2 * (q + 1) : Nat) : ℝ≥0∞)⁻¹ •
    ∑ i : Slot q, ∑ u : Bool, (ν i u).map (choose (X := X) i u)

variable [∀ i u, IsProbabilityMeasure (ν i u)]

instance : IsProbabilityMeasure (mix ν) := by
  constructor
  simp only [mix, smul_apply, smul_eq_mul, sum_apply, measure_univ,
    Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [← Nat.cast_mul, Nat.mul_comm (q + 1) 2]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

variable [∀ i, Countable (X i)] [∀ i, MeasurableSingletonClass (X i)]

theorem choice_measurable (E : Set (Choice X)) : MeasurableSet E := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro i
  exact (Set.to_countable (Sigma.mk i ⁻¹' E)).measurableSet

theorem mix_real (E : Set (Choice X)) :
    (mix ν).real E =
      (∑ i : Slot q, ∑ u : Bool, (ν i u).real (choose i u ⁻¹' E)) /
        (2 * ((q+1 : Nat) : ℝ)) := by
  have eq (i : Slot q) (u : Bool) :
      ((ν i u).map (choose i u)) E = ν i u (choose i u ⁻¹' E) :=
    Measure.map_apply (measurable_of_countable _) (choice_measurable E)
  simp only [measureReal_def, mix, smul_apply, smul_eq_mul, sum_apply,
    eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.sum_ne_top.mpr (fun _ _ ↦ measure_ne_top _ _))]
  simp only [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), Nat.cast_mul, Nat.cast_ofNat,
    div_eq_mul_inv, mul_comm]

theorem mix_average (run : Bool → Choice X → Tick Bool) (p : Odds q) (b : Bool)
    (eq : ∀ i u, (ν i u).real {x | (run b (choose i u x)).value = true} = p i u b) :
    (mix ν).real {x | (run b x).value = true} = average p b := by
  rw [mix_real, average]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ eq i u

theorem uniform_position (i : Slot q) (u : Bool) :
    (mix ν).real {x | x.1 = i ∧ x.2.1 = u} = 1 / (2 * ((q+1 : Nat) : ℝ)) := by
  rw [mix_real]
  have mass (j : Slot q) (v : Bool) :
      (ν j v).real (choose j v ⁻¹' {x : Choice X | x.1 = i ∧ x.2.1 = u}) =
        if j = i then if v = u then (1 : ℝ) else 0 else 0 := by
    by_cases hj : j = i <;> by_cases hv : v = u <;>
      simp [Set.preimage, choose, hj, hv]
  simp only [mass]
  simp

end Proofs.BeeKEM.Security.Cost.Repeat
