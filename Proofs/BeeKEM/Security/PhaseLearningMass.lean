module

public import Proofs.BeeKEM.Security.PhaseLearningCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

variable {w t L : Nat} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]

theorem mean_sum {u : Nat} (f : Fin u → Fin L → ℝ) :
    mean (fun s ↦ ∑ j, f s j) = ∑ j, mean (fun s ↦ f s j) := by
  simp only [mean,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem mean_switch {u : Nat} (f : Fin u → Fin L → ℝ) :
    mean (fun s ↦ mean (f s)) = mean (fun j ↦ mean (fun s ↦ f s j)) := by
  simp only [mean,← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

variable {α : Type} (draw : Fin w → α)

def list (s : Fin (w^t)) (j : Fin t) : α := draw (finFunctionFinEquiv.symm s j)

structure Classes (μ : Measure Ω) (good : Ω → α → Prop) (goal bad : Set Ω)
    (L : Nat) (a : ℝ) where
  part : Fin L → Set Ω
  label : Fin L → Fin w → Bool
  mass : ∀ j, μ.real (part j) ≤ a * rate (label j)
  cover : ∀ ω ∈ goal, ω ∉ bad → ∃ j, ω ∈ part j ∧
    ∀ i, label j i = true → good ω (draw i)

namespace Classes

variable {good : Ω → α → Prop} {goal bad : Set Ω} {a : ℝ}
    {draw} (C : Classes draw μ good goal bad L a)
    (T : Fin (w^t) → Set Ω)

include C

theorem point (sound : ∀ s ω, ω ∈ T s → ω ∈ goal ∧ ∀ j, ¬ good ω (list draw s j))
    (s : Fin (w^t)) :
    μ.real (T s) ≤ μ.real bad +
      ∑ j, if s ∈ failed (C.label j) t then μ.real (C.part j) else 0 := by
  let E := fun j ↦ if s ∈ failed (C.label j) t then C.part j else ∅
  have sub : T s ⊆ bad ∪ ⋃ j ∈ Finset.univ, E j := by
    intro ω h
    by_cases err : ω ∈ bad
    · exact Or.inl err
    obtain ⟨hit,no⟩ := sound s ω h
    obtain ⟨j,mem,works⟩ := C.cover ω hit err
    have fail : s ∈ failed (C.label j) t := (not_seen ..).mp (by
      rintro ⟨r,g⟩
      exact no r (works _ g))
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,by simpa only [E,fail,↓reduceIte] using mem⟩)
  refine (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add le_rfl ?_))
  refine (measureReal_biUnion_finset_le _ E).trans_eq (Finset.sum_congr rfl ?_)
  intro j _
  unfold E
  split <;> simp

theorem bound (pos : 0 < w) (ha : 0 ≤ a)
    (sound : ∀ s ω, ω ∈ T s → ω ∈ goal ∧ ∀ j, ¬ good ω (list draw s j)) :
    mean (fun s ↦ μ.real (T s)) ≤ μ.real bad + L * a / ((t+1 : Nat) : ℝ) := by
  refine (Common.Sample.mean_le (C.point T sound)).trans ?_
  rw [Common.Sample.mean_add,mean_const (Nat.pow_pos pos),mean_sum]
  refine add_le_add le_rfl ((Finset.sum_le_sum
    (fun j _ ↦ no_hit pos ha (C.label j) t (C.mass j))).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,mul_div_assoc]

end Classes

end Proofs.BeeKEM.Security.Live.Phase.Learning
