module

public import Proofs.BeeKEM.Security.SelectLevelsFoldExhaust

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration

open Finset
open scoped ENNReal

namespace Opposing

variable {X I : Type} [Fintype I] [DecidableEq I]

variable (μ : Weights X) (p : X → Prop) (A B : X → Finset I)

def fits (T : Finset I) (x : X) := p x ∧ A x ⊆ T ∧ Disjoint T (B x)

noncomputable def weight (i : I) := μ.value (fun x ↦ p x ∧ i ∈ A x)

noncomputable def minority (i : I) := min (weight μ p A i) (weight μ p B i)

noncomputable def common := univ.filter (fun i ↦ weight μ p B i ≤ weight μ p A i)

def rare (i : I) (x : X) :=
  if weight μ p B i ≤ weight μ p A i then p x ∧ i ∈ B x else p x ∧ i ∈ A x

omit [Fintype I] [DecidableEq I] in
theorem rare_eq (i : I) : μ.value (rare μ p A B i) = minority μ p A B i := by
  unfold rare
  by_cases h : weight μ p B i ≤ weight μ p A i
  · simp only [h,ite_true,minority,min_eq_right h]
    rfl
  simp only [h,ite_false,minority,min_eq_left (le_of_not_ge h)]
  rfl

noncomputable def fill (S T : Finset I) := T ∪ (common μ p A B \ S)

theorem classify (S : Finset I) (x : X) (yes : p x) (clear : Disjoint (A x) (B x)) :
    (∃ i ∈ univ \ S, rare μ p A B i x) ∨
      ∃ T ∈ S.powerset, fits p A B (fill μ p A B S T) x := by
  by_cases bad : ∃ i ∈ univ \ S, rare μ p A B i x
  · exact .inl bad
  refine .inr ⟨A x ∩ S,mem_powerset.mpr inter_subset_right,yes,?_,?_⟩
  · intro i ai
    by_cases mem : i ∈ S
    · exact mem_union_left _ (mem_inter.mpr ⟨ai,mem⟩)
    refine mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem⟩)
    by_contra no
    exact bad ⟨i,mem_sdiff.mpr ⟨mem_univ _,mem⟩,by simp [rare,no,yes,ai]⟩
  refine disjoint_left.mpr fun i mem bi ↦ ?_
  rcases mem_union.mp mem with chosen|kept
  · exact disjoint_left.mp clear (mem_inter.mp chosen).1 bi
  obtain ⟨commonBit,outside⟩ := mem_sdiff.mp kept
  have prefer := (mem_filter.mp commonBit).2
  exact bad ⟨i,mem_sdiff.mpr ⟨mem_univ _,outside⟩,by simp [rare,prefer,yes,bi]⟩

theorem estimate (ok : ∀ x, p x → Disjoint (A x) (B x)) (S : Finset I) :
    μ.value p ≤ (∑ i ∈ univ \ S, minority μ p A B i) +
      ∑ T ∈ S.powerset, μ.value (fits p A B (fill μ p A B S T)) := by
  simp only [← rare_eq]
  refine (μ.mono (fun x h ↦ classify μ p A B S x h (ok x h))).trans ((μ.union_le _ _).trans ?_)
  exact add_le_add (μ.exists_le _ _) (μ.exists_le (fun T ↦ fits p A B (fill μ p A B S T)) _)

end Opposing

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration
