module

public import Proofs.BeeKEM.Security.SelectLevelsGraphAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Rectangles

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X I : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {bad : Set (X × X)} {U A B : Set X} {δ γ : ℝ≥0∞}

theorem peel (ua : A ⊆ U) (ub : B ⊆ U) (ma : MeasurableSet A)
    (mb : MeasurableSet B) (pairs : A ×ˢ B ⊆ bad) (flip : B ×ˢ A ⊆ bad)
    (high : μ A + γ ≤ μ B) (next : γ^2 ≤ (μ.prod μ) (((U \ A) ×ˢ (U \ A)) ∩ bad)) :
    (μ A + γ)^2 ≤ (μ.prod μ) ((U ×ˢ U) ∩ bad) := by
  have rest : γ ≤ μ (B \ A) := by
    apply ENNReal.le_of_add_le_add_left (measure_ne_top μ A)
    have sub : B ⊆ A ∪ (B \ A) := by intro x hx; by_cases yes : x ∈ A <;> grind
    exact high.trans ((measure_mono sub).trans (measure_union_le _ _))
  have dis : Disjoint (((U \ A) ×ˢ (U \ A)) ∩ bad) (A ×ˢ B) :=
    Set.disjoint_left.mpr fun _ x y ↦ x.1.1.2 y.1
  have dis' : Disjoint ((((U \ A) ×ˢ (U \ A)) ∩ bad) ∪ (A ×ˢ B)) ((B \ A) ×ˢ A) := by
    apply Set.disjoint_left.mpr
    rintro z (p|p) q
    · exact p.1.2.2 q.2
    exact q.1.2 p.1
  calc
    _ = γ^2 + μ A * (μ A + γ) + γ * μ A := by ring
    _ ≤ (μ.prod μ) (((U \ A) ×ˢ (U \ A)) ∩ bad) + (μ.prod μ) (A ×ˢ B) +
        (μ.prod μ) ((B \ A) ×ˢ A) := by
      rw [Measure.prod_prod,Measure.prod_prod]
      exact add_le_add (add_le_add next (mul_le_mul_right high _)) (mul_le_mul_left rest _)
    _ ≤ _ := by
      rw [← measure_union dis (ma.prod mb),← measure_union dis' ((mb.diff ma).prod ma)]
      apply measure_mono
      rintro z ((x|x)|x)
      · exact ⟨⟨x.1.1.1,x.1.2.1⟩,x.2⟩
      · exact ⟨⟨ua x.1,ub x.2⟩,pairs x⟩
      exact ⟨⟨ub x.1.1,ua x.2⟩,flip ⟨x.1.1,x.2⟩⟩

variable (pick fail : I → Set X)

def First (U : Set X) (bad : Set (X × X)) : Prop :=
  ∀ V ⊆ U, V.Nonempty → ∃ j, (V ∩ pick j).Nonempty ∧
    (V ∩ pick j) ×ˢ (V ∩ fail j) ⊆ bad ∧ (V ∩ fail j) ×ˢ (V ∩ pick j) ⊆ bad

theorem square [Nonempty I] (mp : ∀ j, MeasurableSet (pick j)) (mf : ∀ j, MeasurableSet (fail j))
    (s : Finset I) (mu : MeasurableSet U) (cover : ∀ j, (U ∩ pick j).Nonempty → j ∈ s)
    (each : ∀ j, δ ≤ μ (U ∩ fail j)) (first : First pick fail U bad) :
    δ^2 ≤ (μ.prod μ) ((U ×ˢ U) ∩ bad) := by
  classical
  induction s using Finset.strongInductionOn generalizing U δ
  rename_i s ih
  rcases U.eq_empty_or_nonempty with rfl|ne
  · obtain ⟨j⟩ := ‹Nonempty I›
    have zero := each j
    simp only [Set.empty_inter,measure_empty,nonpos_iff_eq_zero] at zero
    rw [zero,zero_pow (by decide : 2 ≠ 0)]
    exact bot_le
  obtain ⟨j,hit,pairs,flip⟩ := first U (Set.Subset.refl _) ne
  let A := U ∩ pick j
  let B := U ∩ fail j
  rcases le_total δ (μ A) with low|large
  · calc
      _ ≤ μ A * μ B := by rw [sq]; exact mul_le_mul' low (each j)
      _ = (μ.prod μ) (A ×ˢ B) := (Measure.prod_prod ..).symm
      _ ≤ (μ.prod μ) ((U ×ˢ U) ∩ bad) := measure_mono fun _ p ↦ ⟨⟨p.1.1,p.2.1⟩,pairs p⟩
  obtain ⟨γ,rfl⟩ := exists_add_of_le large
  have ma := mu.inter (mp j)
  refine peel Set.inter_subset_left Set.inter_subset_left ma (mu.inter (mf j)) pairs flip
    (each j) ?_
  refine ih (s.erase j) (Finset.erase_ssubset (cover j hit)) (mu.diff ma) ?_ ?_ ?_
  · rintro l ⟨x,⟨mem,out⟩,use⟩
    refine Finset.mem_erase.mpr ⟨?_,cover l ⟨x,mem,use⟩⟩
    rintro rfl
    exact out ⟨mem,use⟩
  · intro l
    apply ENNReal.le_of_add_le_add_left (measure_ne_top μ A)
    have sub : U ∩ fail l ⊆ A ∪ ((U \ A) ∩ fail l) := by
      intro x hx
      by_cases mem : x ∈ A
      · exact .inl mem
      exact .inr ⟨⟨hx.1,mem⟩,hx.2⟩
    exact (each l).trans ((measure_mono sub).trans (measure_union_le _ _))
  exact fun V sub ↦ first V (sub.trans Set.sdiff_subset)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Rectangles
