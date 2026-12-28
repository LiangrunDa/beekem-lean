module

public import Proofs.BeeKEM.Security.SelectLevelsSharedColumns

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Couple

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Concentration

variable {X A B I : Type} {μ : Weights X} {R S : X → X → Prop}
    {p r : X → Prop} {u δ : ℝ≥0∞}

theorem mask [Fintype I] (need ban : X → Finset I) (bound : Bound μ R u)
    (tiny : u < δ^2)
    (block : ∀ x, p x → ∀ y, p y → ∀ a ∈ need x, a ∈ ban y → R x y) :
    ∃ M : Finset I, μ.value (fun x ↦ p x ∧ ¬(need x ⊆ M ∧ Disjoint M (ban x))) ≤
      Fintype.card I * δ := by
  classical
  let required (a : I) (x : X) := p x ∧ a ∈ need x
  let forbidden (a : I) (x : X) := p x ∧ a ∈ ban x
  let M := univ.filter fun a ↦ δ < μ.value (required a)
  have mem (a : I) : a ∈ M ↔ δ < μ.value (required a) := by simp [M]
  let bad (a : I) (x : X) := if a ∈ M then forbidden a x else required a x
  have few (a : I) : μ.value (bad a) ≤ δ := by
    have rect : μ.value (required a) ≤ δ ∨ μ.value (forbidden a) ≤ δ :=
      bound.side tiny fun x hx y hy ↦ block x hx.1 y hy.1 a hx.2 hy.2
    by_cases use : a ∈ M
    · simpa only [bad,ite_eq_left use] using rect.resolve_left ((mem a).mp use).not_ge
    simpa only [bad,ite_eq_right use] using le_of_not_gt (mt (mem a).mpr use)
  refine ⟨M,(μ.mono ?_).trans (many μ bad few)⟩
  rintro x ⟨hx,no⟩
  by_contra! all
  refine no ⟨fun a ha ↦ ?_,disjoint_left.mpr fun a ha hb ↦ ?_⟩
  · by_contra out
    exact all a (by rw [show bad a x = required a x from ite_eq_right out]; exact ⟨hx,ha⟩)
  exact all a (by rw [show bad a x = forbidden a x from ite_eq_left ha]; exact ⟨hx,hb⟩)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Couple
