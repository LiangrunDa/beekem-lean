module

public import Proofs.BeeKEM.Security.WavePool

@[expose] public section

namespace Proofs.BeeKEM.Security.Wave

open MeasureTheory Finset Batch.Path Averaging

variable {h Q : Nat} {Ω : Type}

noncomputable def pair (h : Nat) (p q : Bool → ℝ) (w : Bool) : ℝ :=
  if h = 0 then 0 else (p w + (1 - q w)) / 2

theorem pair_signed (h : Nat) (p q : Bool → ℝ) :
    2 * (h : ℝ) * diff (pair h p q) = h * (diff p - diff q) := by
  by_cases zero : h = 0
  · simp [zero]
  simp only [pair, diff, ite_eq_right zero]
  ring

theorem pair_eq (f : Bool × Fin h → Bool → ℝ) :
    avg f Prod.mk =
      pair h (average (fun i ↦ f (true, i))) (average (fun i ↦ f (false, i))) := by
  funext b
  by_cases zero : h = 0
  · subst h
    simp [pair, avg, uniform]
  unfold avg uniform
  rw [sum_range_one, two_mul h, sum_range_add, ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  have no (i : Fin h) : ¬ h + i.val < h := by omega
  simp [Row.slot, no, plan, prob, Hybrid.output, pair, zero, average, sum_sub_distrib]
  have ne : (h : ℝ) ≠ 0 := by positivity
  field_simp

noncomputable def board (a : Fin Q → Fin Q → Bool → ℝ) :=
  average (fun i ↦ average (a i))

theorem board_signed (a : Fin Q → Fin Q → Bool → ℝ) :
    (Q : ℝ)^2 * diff (board a) = ∑ i, ∑ j, diff (a i j) := by
  rw [board, pow_two, mul_assoc, average_signed, mul_sum]
  exact sum_congr rfl fun i _ ↦ average_signed (a i)

def sample (f : Fin Q → Fin Q → Bool → Ω → Bool) :=
  select (fun i ↦ select (f i))

theorem sample_law [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Fin Q → Fin Q → Bool → Ω → Bool)
    (p : Fin Q → Fin Q → Bool → ℝ)
    (law : ∀ i j b, μ.real {x | f i j b x = true} = p i j b) (b : Bool) :
    ((Position.draw Q).prod ((Position.draw Q).prod μ)).real {x | sample f b x = true} =
      board p b :=
  select_law _ (fun i ↦ select (f i)) (fun i ↦ average (p i))
    (fun _ _ ↦ measurable_of_countable _)
    (fun i ↦ select_law μ (f i) (p i) (fun _ _ ↦ measurable_of_countable _) (law i)) b

theorem prefix_sum (i : Fin Q) (p : Nat → ℝ) (g : Fin Q → ℝ)
    (step : ∀ j < i, p j.val - p (j.val+1) = g j) (last : p i.val = g i)
    (after : ∀ j, i < j → g j = 0) :
    p 0 = ∑ j, g j := by
  let f (k : Nat) := if k ≤ i.val then p k else 0
  have eq : p 0 = f 0 - f Q := by simp [f, Nat.not_le_of_gt i.isLt]
  rw [eq, ← sum_range_sub' f Q, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j i with lt | rfl | gt
  · exact (show f j.val - f (j.val+1) = p j.val - p (j.val+1) by
      simp [f, Fin.le_def.mp lt.le, Fin.lt_def.mp lt]).trans (step j lt)
  · simp [f, last]
  · simp [f, after j gt, not_le_of_gt (Fin.lt_def.mp gt),
      show ¬ j.val + 1 ≤ i.val by omega]

theorem assemble (p : Fin Q → Nat → Bool → ℝ)
    (a c : Fin Q → Fin Q → Bool → ℝ) (o : Fin Q → Bool → ℝ)
    (step : ∀ i j, j < i → diff (p i j.val) - diff (p i (j.val+1)) =
      2 * (h : ℝ) * (diff (a i j) + diff (c i j)))
    (last : ∀ i, diff (p i i.val) =
      2 * (h : ℝ) * (diff (a i i) + diff (c i i)) + diff (o i))
    (after : ∀ i j, i < j → diff (a i j) = 0 ∧ diff (c i j) = 0) :
    (∑ i, diff (p i 0)) =
      2 * (Q : ℝ)^2 * h * (diff (board a) + diff (board c)) + Q * diff (average o) := by
  have row (i : Fin Q) : diff (p i 0) =
      ∑ j, (2 * (h : ℝ) * (diff (a i j) + diff (c i j)) +
        if j = i then diff (o i) else 0) := by
    apply prefix_sum i (fun r ↦ diff (p i r))
    · intro j lt
      simp [ne_of_lt lt, step i j lt]
    · simpa using last i
    · intro j gt
      obtain ⟨ha, hc⟩ := after i j gt
      simp [ne_of_gt gt, ha, hc]
  simp only [row, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← mul_sum,
    average_signed]
  rw [show 2 * (Q : ℝ)^2 * h = 2 * (h : ℝ) * (Q : ℝ)^2 by ring,
    mul_assoc _ ((Q : ℝ)^2), mul_add ((Q : ℝ)^2), board_signed, board_signed]

end Proofs.BeeKEM.Security.Wave
