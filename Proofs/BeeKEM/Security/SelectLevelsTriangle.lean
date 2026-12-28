module

public import Proofs.BeeKEM.Security.SelectLevelsLayers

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

theorem small_triangle {F : Nat → Nat → Nat → ℝ≥0∞} {H : Nat → Nat}
    (poly : PolyBound H)
    (small : ∀ j : Nat → Nat, (∀ z, j z ≤ H z) → UniformSmall (fun z k ↦ F (j z) z k)) :
    UniformSmall (fun z k ↦ ∑ r ∈ Finset.range (H z+1), F r z k) := by
  apply UniformSmall.iff_schedules.mpr
  intro k pos
  choose j mem high using fun z ↦ Finset.exists_max_image (Finset.range (H z+1))
    (fun r ↦ F r z (k z)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have bound := small j (fun z ↦ Nat.le_of_lt_succ (Finset.mem_range.mp (mem z)))
  refine ((bound.mul_poly (poly.add (PolyBound.const 1))).schedule k pos).mono fun z ↦ ?_
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range (H z+1)) (fun r hr ↦ high z r hr)

namespace TailClose

variable {p : Amount} {t g : Nat → Amount} {R : Nat → Nat}

theorem control_of_selection (poly : PolyBound R)
    (step : ∀ r z k, g r z k = t r z k - t (r+1) z k)
    (ok : ∀ j : Nat → Nat, (∀ z, j z ≤ R z+1) →
      Residual.Close p (fun z k ↦ t (j z) z (clipped q z k))) :
    Control q p t g (fun z ↦ R z+1) := by
  refine (small_triangle (F := error q p t) (poly.add (PolyBound.const 1)) ok).add
    (small_triangle (F := mass q g) poly ?_)
  intro j le
  have a := ok j (fun z ↦ Nat.le_succ_of_le (le z))
  have b := ok (fun z ↦ j z+1) (fun z ↦ Nat.succ_le_succ (le z))
  simp only [mass,magnitude,step]
  exact close_trans a.symm b

theorem control_of_radii (poly : PolyBound R)
    (step : ∀ r z k, g r z k = t r z k - t (r+1) z k)
    (base : p = fun z k ↦ t 0 z (clipped q z k))
    (zero : Residual.Close p (fun z k ↦ t 1 z (clipped q z k)))
    (ok : ∀ j : Nat → Nat, (∀ z, min 1 (R z) ≤ j z ∧ j z ≤ R z) →
      Residual.Close p (fun z k ↦ t (j z + 1) z (clipped q z k))) :
    Control q p t g (fun z ↦ R z+1) := by
  refine control_of_selection poly step ?_
  intro j le
  let i z := max (min 1 (R z)) (j z - 1)
  have bound : ∀ z, min 1 (R z) ≤ i z ∧ i z ≤ R z := by
    intro z
    have := le z
    unfold i
    omega
  have sel := ok i bound
  unfold Residual.Close at *
  refine (zero.add sel).mono fun z k _ ↦ ?_
  by_cases first : j z = 0
  · simp only [magnitude,first,congrFun (congrFun base z) k,sub_self,abs_zero,
      ENNReal.ofReal_zero]
    exact bot_le
  by_cases one : j z = 1
  · simp only [magnitude,one]
    exact le_add_right le_rfl
  have eq : j z = i z+1 := by unfold i; omega
  simp only [magnitude,eq]
  exact le_add_left le_rfl

end TailClose

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
