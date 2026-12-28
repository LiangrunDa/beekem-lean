import Mathlib.Data.Finset.Preimage
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rectangular block matrices for the shared-input construction in BILINEAR_REVIEW.md. -/

namespace BilinearBlocks

noncomputable section

variable {E L W I J R C 𝕂 : Type*} [Field 𝕂]

/-- Keep exactly the labels or wires belonging to one pair of vertices. -/
def slice (s : Finset (E × L)) (e : E) : Finset L :=
  s.preimage (Prod.mk e) (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)

@[simp] theorem mem_slice {s : Finset (E × L)} {e : E} {i : L} :
    i ∈ slice s e ↔ (e, i) ∈ s := Finset.mem_preimage

theorem card_slice_le (s : Finset (E × L)) (e : E) : (slice s e).card ≤ s.card := by
  exact Finset.card_le_card_of_injOn (Prod.mk e)
    (fun _ h ↦ mem_slice.mp h) (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)

/-- The matrix assembled from a family of blocks, one block per pair. -/
def blocks (B : R × C → Matrix I J 𝕂) : Matrix (R × I) (C × J) 𝕂 :=
  Matrix.of fun r c ↦ B (r.1, c.1) r.2 c.2

variable [Finite J] [Finite C]

theorem rank_le_blocks (B : R × C → Matrix I J 𝕂) (e : R × C) :
    (B e).rank ≤ (blocks B).rank :=
  Matrix.rank_submatrix_le (blocks B) (Prod.mk e.1) (Prod.mk e.2)

/-- A rank bound triggered by one missing label transfers to any rectangular array
of repeated copies. No linear independence between copies is assumed. -/
theorem rank_of_missing_label (A : L → Matrix I J 𝕂) (D : W → Matrix I J 𝕂)
    (source : W → L) (k d : ℕ)
    (h : ∀ (s : Finset L) (t : Finset W), s.card ≤ k → t.card ≤ k →
      (∃ i ∈ s, ∀ g ∈ t, source g ≠ i) →
      d ≤ ((∑ i ∈ s, A i) + ∑ g ∈ t, D g).rank)
    (S : Finset ((R × C) × L)) (T : Finset ((R × C) × W))
    (hs : S.card ≤ k) (ht : T.card ≤ k)
    (hmiss : ∃ e i, (e, i) ∈ S ∧ ∀ g, (e, g) ∈ T → source g ≠ i) :
    d ≤ (blocks fun e ↦ (∑ i ∈ slice S e, A i) + ∑ g ∈ slice T e, D g).rank := by
  obtain ⟨e, i, hi, hmiss⟩ := hmiss
  apply le_trans _ (rank_le_blocks _ e)
  apply h _ _ ((card_slice_le S e).trans hs) ((card_slice_le T e).trans ht)
  exact ⟨i, mem_slice.mpr hi, fun g hg ↦ hmiss g (mem_slice.mp hg)⟩

/-- The nonempty label sum condition also transfers, including the extra order k + 1. -/
theorem rank_of_nonempty (A : L → Matrix I J 𝕂) (k d : ℕ)
    (h : ∀ s : Finset L, s.Nonempty → s.card ≤ k + 1 → d ≤ (∑ i ∈ s, A i).rank)
    (S : Finset ((R × C) × L)) (hs : S.card ≤ k + 1) (hne : S.Nonempty) :
    d ≤ (blocks fun e ↦ ∑ i ∈ slice S e, A i).rank := by
  obtain ⟨⟨e, i⟩, hi⟩ := hne
  apply le_trans _ (rank_le_blocks _ e)
  exact h _ ⟨i, mem_slice.mpr hi⟩ ((card_slice_le S e).trans hs)

end

end BilinearBlocks
