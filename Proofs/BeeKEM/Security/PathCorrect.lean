module

public import Proofs.BeeKEM.Security.PathTrial

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path

open MeasureTheory OneSession.Joint
open scoped ENNReal

variable {P : Suite} {W : Type} {h : Nat} {width : Fin h → Nat}

def Reliable (x : Input P W width) : Prop := ∀ j i, (trial x j i).ok

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

namespace Sources

variable (S : Sources P W) {ε : ℝ≥0∞}

theorem failure_le (j : Fin h) (i : Fin (width j))
    (fixed : FixedMessageCorrect P (actualLaw S.pairs S.coins) ε) :
    S.inputs width (failure j i) ≤ ε := by
  let R := FiniteRefresh.refresh (S := Root.Origin P × W) (X := fun l ↦ Layer P (width l)) j
  have mp : MeasurePreserving R ((S.inputs width).prod (S.layer (width j))) (S.inputs width) :=
    FiniteRefresh.refresh_preserving (fun l ↦ S.layer (width l)) (S.root.prod S.side) j
  let E := failure (P := P) (W := W) j i
  rw [← mp.measure_preimage (Set.to_countable E).measurableSet.nullMeasurableSet]
  apply (Measure.prod_apply_le (Set.to_countable (R ⁻¹' E)).measurableSet).trans
  calc
    _ ≤ ∫⁻ _x, ε ∂S.inputs width := by
      apply lintegral_mono
      intro x
      let B := badInputs P (above x.1.1.2 x.2 j).2
      have eq : Prod.mk x ⁻¹' (R ⁻¹' E) = pick i ⁻¹' (actual ⁻¹' B) :=
        Set.ext (refresh_failure j i x)
      have ok := fixed (above x.1.1.2 x.2 j).2
      rw [actualLaw, Measure.map_apply (measurable_of_countable _)
        (Set.to_countable B).measurableSet] at ok
      change S.layer (width j) (Prod.mk x ⁻¹' R ⁻¹' E) ≤ ε
      rw [eq, (S.pick_preserving i).measure_preimage
        (Set.to_countable (actual ⁻¹' B)).measurableSet.nullMeasurableSet]
      exact ok
    _ = ε := by simp

theorem unreliable_le (width : Fin h → Nat)
    (fixed : FixedMessageCorrect P (actualLaw S.pairs S.coins) ε) :
    S.inputs width {x | ¬ Reliable x} ≤ ((∑ j, width j : Nat) : ℝ≥0∞) * ε := by
  have eq : {x : Input P W width | ¬ Reliable x} = ⋃ j, ⋃ i, failure j i := by
    ext x
    simp [Reliable, failure]
  rw [eq, Nat.cast_sum, Finset.sum_mul]
  apply (measure_iUnion_fintype_le _ _).trans
  refine Finset.sum_le_sum fun j _ ↦ ?_
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin (width j), ε :=
      Finset.sum_le_sum fun i _ ↦ S.failure_le j i fixed
    _ = _ := by simp [nsmul_eq_mul]

end Sources
end Proofs.BeeKEM.Security.Batch.Path
