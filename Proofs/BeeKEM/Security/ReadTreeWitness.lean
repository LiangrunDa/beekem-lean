module

public import Proofs.BeeKEM.Security.ReadTree

@[expose] public section

namespace Proofs.BeeKEM.Security.ReadTree

open MeasureTheory FreshTape
open scoped ENNReal

variable {K T : Type} [MeasurableSpace K] (ν : Measure K)

inductive Witness (Q : T → Prop) : Nat → ReadTree K T → Prop where
  | stop {v : T} {d : Nat} (hit : Q v) (pos : 1 ≤ d) : Witness Q d (.stop v)
  | reveal {e d : Nat} {v : K} {go : K → ReadTree K T}
      (sub : Witness Q d (go v)) : Witness Q d (.reveal e v go)
  | ask {e j d a b : Nat} {v : K} {go : K → ReadTree K T}
      (s : Set K) (many : 1 ≤ a * ν s) (le : a*b ≤ d)
      (sub : ∀ z ∈ s, Witness Q b (go z)) : Witness Q d (.ask e j v go)

variable [Countable K] [MeasurableSingletonClass K]
    {Q : T → Prop} {D : ReadTree K T} {d : Nat}

theorem Witness.lower (h : Witness ν Q d D) : 1 ≤ d * D.independent ν Q := by
  induction h with
  | stop hit pos =>
    rw [independent, ite_eq_left hit, mul_one]
    exact_mod_cast pos
  | reveal _ ih => exact ih
  | @ask e j d a b v go s many le _ ih =>
    have mass : ν s ≤ b * (∫⁻ z, (go z).independent ν Q ∂ν) := by
      rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top b),
        ← lintegral_indicator_one (Set.to_countable s).measurableSet]
      refine lintegral_mono fun z ↦ ?_
      by_cases hz : z ∈ s
      · rw [Set.indicator_of_mem hz]
        exact ih z hz
      · rw [Set.indicator_of_notMem hz]
        exact zero_le
    rw [independent]
    apply many.trans
    apply (mul_le_mul_right mass (a : ℝ≥0∞)).trans
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_left (by exact_mod_cast le) _

theorem Witness.tape [IsProbabilityMeasure ν] {f : Nat → Nat → Nat} {free : Nat → Prop}
    (h : Witness ν Q d D) (fresh : D.Fresh f free) :
    1 ≤ d * series ν {t | Q (D.eval (indexed f t))} := by
  rw [fresh.probability ν Q]
  exact h.lower ν

end Proofs.BeeKEM.Security.ReadTree
