module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileAll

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

open Registration

def AccurateOn (bits : Nat → Nat) (a : Nat) (p : Nat → Nat → ℝ≥0∞) :=
  Accuracy a fun z k ↦ active (bits z) (p z k)

theorem small_iff_accurate {p : Nat → Nat → ℝ≥0∞} :
    SmallOn bits p ↔ ∀ a, AccurateOn bits a p :=
  UniformSmall.iff_accuracy

theorem accurate_close {p s t : Amount} {a : Nat} (close : Residual.Close p s)
    (small : Accuracy (a+1) (magnitude fun z k ↦ s z k - t z k)) :
    Accuracy a (magnitude fun z k ↦ p z k - t z k) := by
  refine ((close.accuracy (a+1)).add small).mono fun z k _ ↦ ?_
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

def Approximate (bits : Nat → Nat) (d : Target.Selectors m q)
    (mass : PublicEvent m → Nat → Nat → ℝ≥0∞) :=
  ∀ a : Nat, Admission.Compact d fun e ↦ AccurateOn bits a (mass e)

variable {d : Target.Selectors m q} {mass : PublicEvent m → Nat → Nat → ℝ≥0∞}

theorem approximate_of_compact
    (good : Admission.Compact d fun e ↦ SmallOn bits (mass e)) : Approximate bits d mass :=
  fun a ↦ ⟨good.event,good.common,small_iff_accurate.mp good.few a⟩

theorem approximate_of_sampling
    (good : ∀ a, Admission.Sampled d fun e ↦ AccurateOn bits a (mass e))
    (pm : PolyBound m) (pq : PolyBound q) : Approximate bits d mass :=
  fun a ↦ (good a).compact pm pq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
