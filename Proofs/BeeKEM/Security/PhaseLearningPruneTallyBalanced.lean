module

public import Mathlib.Data.Nat.Dist
public import Proofs.BeeKEM.Security.PhaseLearningPruneTallyCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Wide.Select.Lottery.Retry (mean_diff)

variable {α : Type*} [Fintype α] {u v w : Nat}

def distance (p : Bool → α → Bool) :=
  Nat.dist (yes (p true)).card (yes (p false)).card

theorem abs_formula (p : Bool → α → Bool) :
    |margin p| = (distance p : ℝ) / Fintype.card α := by
  rw [formula,abs_div,Nat.abs_cast,distance]
  rcases le_total (yes (p true)).card (yes (p false)).card with le|le
  · rw [Nat.dist_eq_sub_of_le le,Nat.cast_sub le,abs_sub_comm,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast le)
  · rw [Nat.dist_eq_sub_of_le_right le,Nat.cast_sub le,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast le)

theorem numeric (p : Bool → α → Bool) (pos : 0 < Fintype.card α) (z d : Nat) :
    (z : ℝ≥0∞)^d * ENNReal.ofReal |margin p| ≤ 1 ↔ z^d * distance p ≤ Fintype.card α := by
  rw [abs_formula,← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ z),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one, ← mul_div_assoc,
    div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Iff.rfl

variable {U : Nat → Type*} [∀ z, Fintype (U z)]

def Balanced (p : ∀ z, Nat → Bool → U z → Bool) : Prop :=
  ∀ d : Nat, ∃ l : Nat, ∀ z ≥ l, ∀ k : Nat, 1 ≤ k →
    z^d * distance (p z k) ≤ Fintype.card (U z)

theorem balanced_iff (p : ∀ z, Nat → Bool → U z → Bool) (pos : ∀ z, 0 < Fintype.card (U z)) :
    UniformSmall (Residual.magnitude (fun z k ↦ margin (p z k))) ↔ Balanced p := by
  simp only [UniformSmall.iff_accuracy, Accuracy, Residual.magnitude, Balanced,
    numeric _ (pos _)]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally
