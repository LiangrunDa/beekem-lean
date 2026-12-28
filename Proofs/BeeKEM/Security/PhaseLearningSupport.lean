module

public import Proofs.BeeKEM.Security.PhaseLearningRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

variable {Ω : Type} [MeasurableSpace Ω] {w L t : Nat}
    {μ : Measure Ω} [IsFiniteMeasure μ] {a b : ℝ}
    {goal : Set Ω} {serve : Ω → Fin w → Prop}

def Supports (μ : Measure Ω) (goal : Set Ω) (serve : Ω → Fin w → Prop)
    (L : Nat) (a b : ℝ) : Prop :=
  0 ≤ a ∧ ∃ bad : Set Ω, μ.real bad ≤ b ∧ Nonempty (Classes id μ serve goal bad L a)

theorem Supports.bound (ok : Supports μ goal serve L a b)
    (pos : 0 < w) (T : Fin (w^t) → Set Ω)
    (fail : ∀ s ω, ω ∈ T s → ω ∈ goal ∧
      ∀ j, ¬ serve ω (finFunctionFinEquiv.symm s j)) :
    mean (fun s ↦ μ.real (T s)) ≤ b + L * a / ((t+1 : Nat) : ℝ) := by
  obtain ⟨ha,bad,hb,⟨C⟩⟩ := ok
  exact (C.bound T pos ha fail).trans (add_le_add hb le_rfl)

omit [IsFiniteMeasure μ] in
theorem Supports.by_label {α : Type} [DecidableEq α]
    (assign : Ω → α) (sample : Fin w → α) (types : Fin L → α)
    (bad : Set Ω) (base : μ.real bad ≤ b) (ha : 0 ≤ a)
    (mass : ∀ j, μ.real {ω | ω ∈ goal ∧ ω ∉ bad ∧ assign ω = types j} ≤
      a * rate (fun i ↦ decide (sample i = types j)))
    (all : ∀ ω ∈ goal, ω ∉ bad → ∃ j, assign ω = types j)
    (works : ∀ ω ∈ goal, ω ∉ bad → ∀ i, sample i = assign ω → serve ω i) :
    Supports μ goal serve L a b := by
  refine ⟨ha,bad,base,⟨⟨fun j ↦ {ω | ω ∈ goal ∧ ω ∉ bad ∧ assign ω = types j},
    fun j i ↦ decide (sample i = types j),mass,?_⟩⟩⟩
  intro ω mem outside
  obtain ⟨j,eq⟩ := all ω mem outside
  exact ⟨j,⟨mem,outside,eq⟩,fun i hi ↦ works ω mem outside i ((of_decide_eq_true hi).trans eq.symm)⟩

theorem Supports.same_law {α : Type} [DecidableEq α]
    (assign : Ω → α) (sample : Fin w → α) (types : Fin L → α)
    (law : ∀ j, μ.real {ω | assign ω = types j} =
      rate (fun i ↦ decide (sample i = types j)))
    (bad : Set Ω) (base : μ.real bad ≤ b)
    (all : ∀ ω ∈ goal, ω ∉ bad → ∃ j, assign ω = types j)
    (works : ∀ ω ∈ goal, ω ∉ bad → ∀ i, sample i = assign ω → serve ω i) :
    Supports μ goal serve L 1 b := by
  refine by_label assign sample types bad base (by norm_num) ?_ all works
  intro j
  rw [one_mul,← law]
  exact measureReal_mono fun _ mem ↦ mem.2.2

theorem mean_scale {u : Nat} (c : ℝ) (f : Fin u → ℝ) :
    mean (fun i ↦ c * f i) = c * mean f := by
  unfold mean
  rw [← mul_div_assoc,Finset.mul_sum]

end Proofs.BeeKEM.Security.Live.Phase.Learning
