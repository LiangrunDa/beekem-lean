module

public import Proofs.BeeKEM.Security.SelectLevelsLocalCellsFilter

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

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

namespace LocalCells

variable {s : Schedule q} {x y : Amount} {l c : Nat} {f : Nat → Nat}

theorem fixed {p : Nat → Nat → ℝ≥0∞} (good : Precise s a p) :
    Accuracy a (fun z _ ↦ p z (s.win z)) := by
  obtain ⟨n,le⟩ := good
  exact ⟨n,fun z hz _ _ ↦ le z hz⟩

theorem scale {p r : Nat → Nat → ℝ≥0∞}
    (poly : ∀ z ≥ l, f z ≤ z^c)
    (le : ∀ z, p z (s.win z) ≤ f z * r z (s.win z))
    (good : Precise s (a+c) r) : Precise s a p := by
  obtain ⟨n,bound⟩ := (fixed good).scale poly
  exact ⟨n,fun z hz ↦ (mul_le_mul_right (le z) _).trans (bound z hz 1 le_rfl)⟩

theorem add (error : Precise s (a+1) (magnitude (fun z k ↦ x z k - y z k)))
    (good : Precise s (a+1) (magnitude y)) : Precise s a (magnitude x) := by
  obtain ⟨n,bound⟩ := (fixed error).add (fixed good)
  refine ⟨n,fun z hz ↦ le_trans (mul_le_mul_right ?_ _) (bound z hz 1 le_rfl)⟩
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_add_cancel] using
    abs_add_le (x z (s.win z) - y z (s.win z)) (y z (s.win z))

theorem transfer
    (near : Residual.Close (fun z k ↦ x z (clipped q z k)) (fun z k ↦ y z (clipped q z k)))
    (good : Precise s (a+1) (magnitude y)) : Precise s a (magnitude x) := by
  apply add _ good
  obtain ⟨l,le⟩ := near.schedule s.win s.pos (a+1)
  refine ⟨l,fun z hz ↦ ?_⟩
  have eq : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  simpa only [magnitude,eq] using le z hz

open Spot (Score Additive component variation)

theorem maximum (s : Schedule q) (d : Target.Selectors m q) (G : Grouping m q)
    (p : PublicEvent m) (F : Score m) (sum : ∀ z k, Additive (F z k)) :
    ∃ j : Choice G, ∀ z, ENNReal.ofReal |F z (s.win z) (p z (s.win z))| ≤
      G.size z * ENNReal.ofReal |component d p G F z (s.win z) (j z)| := by
  obtain ⟨j,bound⟩ := largest d G p F s
  refine ⟨j,fun z ↦ ?_⟩
  have eq : F z (s.win z) (p z (s.win z)) =
      ∑ r, component d p G F z (s.win z) r := by
    simpa only [Finset.mem_univ,and_true,component] using
      (sum z (s.win z)).cells (p z (s.win z)) (Spot.label d G z (s.win z)) Finset.univ
  rw [eq,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_trans (Finset.abs_sum_le_sum_abs _ _) (bound z))

end LocalCells

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
