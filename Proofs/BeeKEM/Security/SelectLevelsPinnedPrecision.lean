module

public import Proofs.BeeKEM.Security.SelectLevelsPinnedSpread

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

def Precise (s : Schedule q) (a : Nat) (X : Nat → Nat → ℝ≥0∞) :=
  ∃ l : Nat, ∀ z ≥ l, (z : ℝ≥0∞)^a * X z (s.win z) ≤ 1

theorem along {x : Amount}
    (all : ∀ s : Schedule q, Negligible (fun z ↦ magnitude x z (s.win z))) :
    WindowSmall q x := by
  rw [← window_iff,UniformSmall.iff_schedules]
  exact fun w pos ↦ all (.of q w pos)

theorem drop {x y t : Amount}
    (late : WindowSmall q x)
    (near : Residual.Close t (fun z k ↦ x z (clipped q z k) + y z (clipped q z k))) :
    Residual.Close t (fun z k ↦ y z (clipped q z k)) := by
  refine close_trans near ?_
  refine ((window_iff q _).mpr late).mono fun z k _ ↦ ?_
  simp only [magnitude,add_sub_cancel_right,le_refl]

theorem approximate {t : Amount} {r : Nat → Amount}
    (near : ∀ b, Residual.Close t (fun z k ↦ r b z (clipped q z k)))
    (ok : ∀ (s : Schedule q) (a : Nat), ∃ b, Precise s a (magnitude (r b))) :
    UniformSmall (magnitude t) := by
  refine UniformSmall.iff_schedules.mpr fun w pos a ↦ ?_
  obtain ⟨b,l,yes⟩ := ok (.of q w pos) (a+1)
  let x := fun z ↦ r b z (clipped q z (w z))
  have one : Accuracy (a+1) (fun z _ ↦ ENNReal.ofReal |t z (w z) - x z|) := by
    obtain ⟨j,good⟩ := (near b).schedule w pos (a+1)
    exact ⟨j,fun z hz _ _ ↦ good z hz⟩
  have two : Accuracy (a+1) (fun z _ ↦ ENNReal.ofReal |x z|) :=
    ⟨l,fun z hz _ _ ↦ yes z hz⟩
  obtain ⟨j,total⟩ := one.add two
  refine ⟨j,fun z hz ↦ le_trans (mul_le_mul_right ?_ _) (total z hz 1 le_rfl)⟩
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_add_cancel] using abs_add_le (t z (w z) - x z) (x z)

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
