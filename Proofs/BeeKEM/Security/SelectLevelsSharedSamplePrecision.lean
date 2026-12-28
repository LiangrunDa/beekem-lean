module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSampleFixed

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

open SharedSample (Above)

theorem precise_of_above (s : Schedule q) (a : Nat) {x y : Amount}
    {X Y : Nat → Nat → ℝ≥0∞} {m : Nat → ℝ≥0∞}
    (near : Residual.Close (fun z k ↦ x z (clipped q z k))
      (fun z k ↦ y z (clipped q z k)))
    (dom : ∀ z, magnitude y z (s.win z) ≤ m z)
    (old : ∀ z, X z (s.win z) = magnitude x z (s.win z))
    (same : ∀ z, Above z (a+1) (m z) → Y z (s.win z) = X z (s.win z))
    (good : Precise s (a+1) Y) : Precise s a X := by
  classical
  let err := fun z ↦ ENNReal.ofReal |x z (s.win z) - y z (s.win z)|
  have first : Accuracy (a+1) (fun z _ ↦ err z) := by
    obtain ⟨l,le⟩ := near.schedule s.win s.pos (a+1)
    refine ⟨l,fun z hz _ _ ↦ ?_⟩
    have eq : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
    simpa only [err,magnitude,eq] using le z hz
  let low := fun z ↦ if Above z (a+1) (m z) then 0 else m z
  have second : Accuracy (a+1) (fun z _ ↦ low z) := by
    refine ⟨2,fun z large _ _ ↦ ?_⟩
    simp only [low]
    split
    · simp
    next no => exact (lt_of_not_ge fun h ↦ no ⟨large,h⟩).le
  obtain ⟨l,under⟩ := first.add second
  obtain ⟨r,over⟩ := good
  refine ⟨max 1 (max l r),fun z hz ↦ ?_⟩
  obtain ⟨one,start⟩ := max_le_iff.mp hz
  by_cases high : Above z (a+1) (m z)
  · rw [← same z high]
    exact (mul_le_mul_left (pow_le_pow_right₀ (by exact_mod_cast one : (1 : ℝ≥0∞) ≤ z)
      (Nat.le_succ a)) _).trans (over z (max_le_iff.mp start).2)
  rw [old]
  have bound : magnitude x z (s.win z) ≤ err z + low z := by
    rw [show low z = m z from ite_eq_right high]
    refine le_trans ?_ (add_le_add le_rfl (dom z))
    simp only [magnitude,err,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [sub_add_cancel] using
      abs_add_le (x z (s.win z) - y z (s.win z)) (y z (s.win z))
  exact (mul_le_mul_right bound _).trans (under z (max_le_iff.mp start).1 1 le_rfl)

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
