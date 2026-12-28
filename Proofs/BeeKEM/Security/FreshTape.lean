module

public import Mathlib.Probability.ProductMeasure

@[expose] public section

namespace Proofs.BeeKEM.Security.FreshTape

open MeasureTheory

variable {X Y K : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace K]

theorem sections [Countable X] [MeasurableSingletonClass X] {E : Set (X × Y)}
    (h : ∀ x, MeasurableSet (Prod.mk x ⁻¹' E)) : MeasurableSet E := by
  have eq : E = ⋃ x : X, ({x} : Set X) ×ˢ (Prod.mk x ⁻¹' E) := by ext p; simp
  rw [eq]
  exact MeasurableSet.iUnion fun x ↦ (measurableSet_singleton _).prod (h x)

noncomputable abbrev series (ν : Measure K) [IsProbabilityMeasure ν] :=
  Measure.infinitePi fun _ : Nat ↦ ν

def replace (i : Nat) (p : K × (Nat → K)) := Function.update p.2 i p.1

theorem measurable_replace (i : Nat) : Measurable (replace (K := K) i) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases eq : j = i
  · subst j
    simpa only [replace, Function.update_self] using
      (measurable_fst (α := K) (β := Nat → K))
  · simp only [replace, Function.update_of_ne eq]
    exact (measurable_pi_apply j).comp measurable_snd

variable (ν : Measure K) [IsProbabilityMeasure ν]

theorem preserving (i : Nat) :
    MeasurePreserving (replace i) (ν.prod (series ν)) (series ν) := by
  refine ⟨measurable_replace i, Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  rw [Measure.map_apply (measurable_replace i) (.pi s.countable_toSet ht)]
  by_cases hi : i ∈ s
  · have rect : replace i ⁻¹' (Set.pi (↑s : Set Nat) t) =
        t i ×ˢ Set.pi (↑(s.erase i) : Set Nat) t := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe,
        Finset.mem_erase, replace]
      exact ⟨fun h ↦ ⟨by simpa using h i hi,
        fun j hj ↦ by simpa [Function.update_of_ne hj.1] using h j hj.2⟩,
        fun h j hj ↦ by
          by_cases eq : j = i
          · subst j
            simpa using h.1
          · simpa [Function.update_of_ne eq] using h.2 j ⟨eq, hj⟩⟩
    rw [rect, Measure.prod_prod, series,
      Measure.infinitePi_pi _ (fun j hj ↦ ht j (Finset.mem_of_mem_erase hj))]
    exact Finset.mul_prod_erase s (fun j ↦ ν (t j)) hi
  · have rect : replace i ⁻¹' (Set.pi (↑s : Set Nat) t) =
        Set.univ ×ˢ Set.pi (↑s : Set Nat) t := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Set.mem_univ, true_and, replace]
      exact forall_congr' fun j ↦ forall_congr' fun hj ↦ by
        rw [Function.update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj))]
    rw [rect, Measure.prod_prod, measure_univ, one_mul, series, Measure.infinitePi_pi _ ht]

end Proofs.BeeKEM.Security.FreshTape
