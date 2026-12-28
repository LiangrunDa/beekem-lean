module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

namespace Proofs.BeeKEM.Security.FiniteRefresh

open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
  [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i))
  [∀ i, IsProbabilityMeasure (ν i)]

def replace (i : I) (x : (∀ j, X j) × X i) := Function.update x.1 i x.2

omit [Fintype I] in
theorem measurable_replace (i : I) : Measurable (replace (X := X) i) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases e : j = i
  · subst j
    simpa only [replace, Function.update_self] using
      (measurable_snd (α := ∀ j, X j) (β := X i))
  · simp only [replace, Function.update_of_ne e]
    exact (measurable_pi_apply j).comp measurable_fst

theorem preserving (i : I) :
    MeasurePreserving (replace i) ((Measure.pi ν).prod (ν i)) (Measure.pi ν) := by
  refine ⟨measurable_replace i, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_replace i) (.pi Set.countable_univ (fun j _ ↦ hs j))]
  have rect : replace i ⁻¹' Set.univ.pi s =
      Set.pi (↑(Finset.univ.erase i) : Set I) s ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_erase,
      Finset.mem_univ, Set.mem_univ, and_true, forall_const, replace]
    exact ⟨fun h ↦ ⟨fun j d ↦ by simpa [Function.update_of_ne d] using h j,
        by simpa using h i⟩, fun h j ↦ by
      by_cases e : j = i
      · subst j
        simpa using h.2
      · simpa [Function.update_of_ne e] using h.1 j e⟩
  rw [rect, Measure.prod_prod, Measure.pi_pi_finset, mul_comm]
  exact Finset.mul_prod_erase _ (fun j ↦ ν j (s j)) (Finset.mem_univ i)

variable {S : Type} [MeasurableSpace S]

def refresh (i : I) (x : (S × (∀ j, X j)) × X i) : S × (∀ j, X j) :=
  (x.1.1, Function.update x.1.2 i x.2)

theorem refresh_preserving (ρ : Measure S) [SFinite ρ] (i : I) :
    MeasurePreserving (refresh i) ((ρ.prod (Measure.pi ν)).prod (ν i)) (ρ.prod (Measure.pi ν)) :=
  ((MeasurePreserving.id ρ).prod (preserving ν i)).comp
    (measurePreserving_prodAssoc ρ (Measure.pi ν) (ν i))

end Proofs.BeeKEM.Security.FiniteRefresh
