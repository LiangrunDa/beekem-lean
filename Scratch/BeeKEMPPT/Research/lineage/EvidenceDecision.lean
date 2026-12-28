import Mathlib.LinearAlgebra.Dimension.Finite

namespace Proofs.BeeKEM.Security.EvidenceDecision

open Submodule

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Removing the block labelled i makes some row unavailable. -/
def Essential (K : Type*) [Field K] [Module K V] (S : ι → Set V) (i : ι) : Prop :=
  ∃ v ∈ S i, v ∉ span K {w | ∃ j, j ≠ i ∧ w ∈ S j}

theorem hidden (S : ι → Set V) (i : ι) (ℓ : V →ₗ[K] K)
    (h₁ : ∀ j, j ≠ i → ∀ v ∈ S j, ℓ v = 0)
    (h₂ : ∃ v ∈ S i, ℓ v ≠ 0) :
    Essential K S i := by
  obtain ⟨v, hv, hn⟩ := h₂
  have h : span K {w | ∃ j, j ≠ i ∧ w ∈ S j} ≤ LinearMap.ker ℓ := by
    apply span_le.mpr
    rintro w ⟨j, hj, hw⟩
    exact h₁ j hj w hw
  exact ⟨v, hv, fun hm => hn (h hm)⟩

theorem budget (S : ι → Set V) (U : Submodule K V) [Module.Finite K U]
    (hU : ∀ i, S i ⊆ U) (I : Finset ι)
    (h : ∀ i ∈ I, Essential K S i) :
    I.card ≤ Module.finrank K U := by
  choose v hv hn using (fun i : I => h i i.property)
  have hi : LinearIndependent K v := by
    apply linearIndependent_iff_notMem_span.mpr
    intro i hm
    apply hn i
    refine span_mono ?_ hm
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, fun hji => hj.2 (Subtype.ext hji), hv j⟩
  let w : I → U := fun i => ⟨v i, hU i (hv i)⟩
  have hw : LinearIndependent K w := LinearIndependent.of_comp U.subtype hi
  simpa only [Fintype.card_coe] using hw.fintype_card_le_finrank

end Proofs.BeeKEM.Security.EvidenceDecision
