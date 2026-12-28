module

public import Scratch.BeeKEMPPT.Research.fresh_machine.PooledEntropy

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Function Real

noncomputable section

variable {L A E : Type} [LinearOrder L] [Fintype L] [Fintype A] [DecidableEq A]
  [Fintype E] [DecidableEq E] [Nonempty E]

def PriorContext (g : L → (L → E) → A) : Prop :=
  ∀ j i, j ≤ i → ∀ k e, g j (update k i e) = g j k

def pooledEntry (g : L → (L → E) → A) (l : L) (x : L → E) :=
  withValue (g l) (fun k ↦ k l) x

def pooledFactors (m : (L → E) → ℝ) (g : L → (L → E) → A) (l : L) :=
  fitted m (g l) (fun k ↦ k l)

def pooledLaw (m : (L → E) → ℝ) (g : L → (L → E) → A) :=
  localLaw (pooledEntry g) (pooledFactors m g)

omit [Fintype L] [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E] [Nonempty E] in
theorem entry_order {g : L → (L → E) → A} (prior : PriorContext g) :
    OrderedTables (pooledEntry g) := by
  intro j i lt k e
  simp only [pooledEntry,withValue,prior _ _ lt.le,update_of_ne lt.ne]

omit [Fintype A] in
theorem pooled_law {m : (L → E) → ℝ} {g : L → (L → E) → A}
    (nn : ∀ k, 0 ≤ m k) (prior : PriorContext g) :
    Dist (pooledLaw m g) := by
  refine product_law (pooledEntry g) (pooledFactors m g) (entry_order prior) ?_
    (fun l z ↦ fitted_nn m (g l) (fun k ↦ k l) nn z)
  intro i k
  simp only [pooledEntry,withValue,prior i i le_rfl,update_self]
  exact fitted_sum m (g i) (fun x ↦ x i) (g i k)

omit [Fintype A] [Nonempty E] in
theorem pooled_positive {m : (L → E) → ℝ} (g : L → (L → E) → A)
    (nn : ∀ k, 0 ≤ m k) {k : L → E} (h : 0 < m k) : 0 < pooledLaw m g k :=
  prod_pos fun l _ ↦ (fitted_pos m (g l) (fun x ↦ x l) nn h).1

def tabCost (m : (L → E) → ℝ) (g : L → (L → E) → A) :=
  ∑ l, conditionalCost m (g l) (fun k ↦ k l)

omit [Nonempty E] in
theorem pooled_log {m : (L → E) → ℝ} (g : L → (L → E) → A)
    (nn : ∀ k, 0 ≤ m k) :
    meanOf m (fun k ↦ log (pooledLaw m g k)) = -tabCost m g := by
  have e : meanOf m (fun k ↦ log (pooledLaw m g k)) =
      ∑ l, meanOf m (fun k ↦ log (pooledFactors m g l (pooledEntry g l k))) := by
    unfold meanOf
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sum]
    rcases (nn k).eq_or_lt with h|h
    · simp [← h]
    · exact congrArg (m k * ·) (log_prod (prod_ne_zero_iff.mp (pooled_positive g nn h).ne'))
  rw [e,tabCost,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ fitted_log _ _ _ nn

end
end BeeKEM.GateFlow
