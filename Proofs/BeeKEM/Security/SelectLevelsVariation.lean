module

public import Proofs.BeeKEM.Security.SelectLevelsLayerFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

theorem close_self (p : Amount) : Residual.Close p p := by
  refine ⟨_,Negligible.zero,fun z k _ ↦ ?_⟩
  simp [magnitude]

theorem close_trans {p u v : Amount} (left : Residual.Close p u)
    (right : Residual.Close u v) : Residual.Close p v := by
  unfold Residual.Close at *
  refine (left.add right).mono fun z k _ ↦ ?_
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

theorem small_sum {f : Nat → Nat → Nat → ℝ≥0∞} (N : Nat)
    (every : ∀ r < N, UniformSmall (f r)) :
    UniformSmall fun z k ↦ ∑ r ∈ Finset.range N, f r z k := by
  induction N with
  | zero => exact ⟨_,Negligible.zero,fun _ _ _ ↦ by simp⟩
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun r lt ↦ every r (Nat.lt_succ_of_lt lt)).add (every n (Nat.lt_succ_self n))

def TailClose (q : Nat → Nat) (p : Amount) (t : Nat → Amount) : Prop :=
  ∀ r, Residual.Close p (fun z k ↦ t r z (clipped q z k))

namespace TailClose

variable {p : Amount} {t g : Nat → Amount} (ok : TailClose q p t)
    (step : ∀ r z k, g r z k = t r z k - t (r+1) z k)

include ok

theorem between (a b : Nat) : WindowSmall q (fun z k ↦ t a z k - t b z k) :=
  (window_iff _ _).mp (close_trans (ok a).symm (ok b))

theorem tail_iff (r : Nat) : UniformSmall (magnitude p) ↔ WindowSmall q (t r) :=
  (ok r).iff_small.trans (window_iff q (t r))

theorem finite (n : Nat) : UniformSmall (fun z k ↦ ∑ r ∈ Finset.range n,
    ENNReal.ofReal |p z k - t r z (clipped q z k)|) :=
  small_sum (f := fun r z k ↦ ENNReal.ofReal |p z k - t r z (clipped q z k)|)
    n (fun r _ ↦ ok r)

include step

theorem single (r : Nat) : WindowSmall q (g r) := by
  rw [show g r = fun z k ↦ t r z k - t (r+1) z k from funext fun _ ↦ funext fun _ ↦ step _ _ _]
  exact ok.between _ _

theorem variation (n : Nat) : UniformSmall (fun z k ↦ ∑ r ∈ Finset.range n,
    magnitude (g r) z (clipped q z k)) :=
  small_sum (f := fun r z k ↦ magnitude (g r) z (clipped q z k)) n
    (fun r _ ↦ (window_iff q _).mpr (ok.single step r))

end TailClose

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
