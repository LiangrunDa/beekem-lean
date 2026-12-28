module

public import Proofs.BeeKEM.PPT.Frontier.LitFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open Classical
open Live.Wide.Select.Lottery.Retry (mean)
open Live.Phase.Learning (Packing leave_one)

theorem packing_of_finset {α : Type} [DecidableEq α] {L : Nat}
    (G : α → Prop) (R : α → α → Prop) (self : ∀ x, G x → R x x)
    (packed : ∀ U : Finset α, (∀ x ∈ U, G x) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ R x y) → U.card ≤ L) :
    Packing {x | G x} (fun y x ↦ R x y) L := by
  intro n x s good apart
  have inj : Set.InjOn x ↑s := by
    intro i hi j hj eq
    by_contra ne
    apply apart i hi j hj ne
    rw [eq]
    exact self _ (good j hj)
  rw [← Finset.card_image_iff.mpr inj]
  apply packed
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact good i hi
  intro a ha b hb ne
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  exact apart j hj i hi (fun eq ↦ ne (congrArg x eq.symm))

theorem exchange {w L : Nat} (hw : 0 < w) (N : Nat)
    (G : Fin w → Prop) (R : Fin w → Fin w → Prop) (self : ∀ x, G x → R x x)
    (packed : ∀ U : Finset (Fin w), (∀ x ∈ U, G x) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ R x y) → U.card ≤ L) :
    (mean fun v : Fin (w^N) ↦ mean fun x : Fin w ↦
      if G x ∧ ¬ ∃ j : Fin N, R x (finFunctionFinEquiv.symm v j) then (1 : ℝ) else 0) ≤
      (L : ℝ) / ((N : ℝ) + 1) := by
  let loss (t : Fin N → Fin w) (x : Fin w) :=
    if G x ∧ ¬ ∃ j, R x (t j) then (1 : ℝ) else 0
  have cap := (packing_of_finset G R self packed).limit N
  have total := leave_one hw loss L fun x ↦ by
    unfold loss
    rw [Finset.sum_boole]
    exact Nat.cast_le.mpr (cap x _ fun _ hi ↦ (Finset.mem_filter.mp hi).2)
  simpa only [Nat.cast_add, Nat.cast_one] using total

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
