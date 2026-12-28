module

public import Proofs.BeeKEM.Security.PhasePrivateIdealReduction

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Ideal

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

open Residual (Amount)
open Randomize (avg product)
variable {m q h N B w r : Nat → Nat} {S : ∀ z, Sources (P z) Unit}
    {a u v : Nat → Amount}

theorem mean_stage (a : Nat → Amount) (r N : Nat → Nat) (z k : Nat) :
    avg (count r) a z k / (N z : ℝ) =
      mean (fun j : Fin (count r z) ↦ a j.val z k / (N z : ℝ)) := by
  simp only [Randomize.avg,mean,← Finset.sum_div]
  ring

variable (pos : ∀ z, 0 < w z) (pn : ∀ z, 0 < N z)
include pos pn

theorem raw_estimate
    (D : Nat → Randomize.Original P bits m q h (product w (Phase.width bits q N B)))
    (bound : ∀ j, Phase.Auto.Estimate N q h B (a j) (Randomize.rawTerm (D j) S) (u j) (v j)) :
    Phase.Auto.Estimate N q h B (avg (count r) a)
      (Randomize.rawTerm (Randomize.raw (count r) D) S) (avg (count r) u) (avg (count r) v) := by
  intro z k hk
  have valid := Nat.mul_pos (pn z) (Nat.pow_pos (n := bits z*(q z+1)) (by decide : 0 < 2))
  have test (b : Bool) := raw_average (Plain.inputs m q h S bits z) (B := B z)
    (Nat.mul_pos (pos z) valid) (Nat.mul_assoc _ _ _).symm (positive r z)
    (fun j ↦ D j.val b z k)
    (fun j ↦ 2 * (B z : ℝ) * ((q z+1 : Nat) : ℝ) * h z * Randomize.rawTerm (D j.val) S b z k)
    (fun _ ↦ 0) (fun _ ↦ (zero_add _).symm)
  simp only [mean_zero,zero_add] at test
  have ok := Bounds.average (u := count r z) (fun j ↦ bound j.val z k hk)
  simp only [Phase.Auto.charge] at ok
  rw [test false,test true] at ok
  rw [mean_stage]
  exact ok

theorem flex_estimate
    (D : Nat → Randomize.Derived P bits m q h (product w (Phase.width bits q N B)))
    (bound : ∀ j, Phase.Auto.Estimate N q h B (a j) (Randomize.flexTerm (D j) S) (u j) (v j)) :
    Phase.Auto.Estimate N q h B (avg (count r) a)
      (Randomize.flexTerm (Randomize.flex (count r) D) S) (avg (count r) u) (avg (count r) v) := by
  intro z k hk
  have valid := Nat.mul_pos (pn z) (Nat.pow_pos (n := bits z*(q z+1)) (by decide : 0 < 2))
  have test (b : Bool) := flex_average (Plain.inputs m q h S bits z) (B := B z)
    (Nat.mul_pos (pos z) valid) (Nat.mul_assoc _ _ _).symm (positive r z)
    (fun j ↦ D j.val b z k)
    (fun j ↦ 2 * (B z : ℝ) * ((q z+1 : Nat) : ℝ) * h z * Randomize.flexTerm (D j.val) S b z k)
    (fun _ ↦ 0) (fun _ ↦ (zero_add _).symm)
  simp only [mean_zero,zero_add] at test
  have ok := Bounds.average (u := count r z) (fun j ↦ bound j.val z k hk)
  simp only [Phase.Auto.charge] at ok
  rw [test false,test true] at ok
  rw [mean_stage]
  exact ok

end Proofs.BeeKEM.Security.Live.Phase.Private.Ideal
