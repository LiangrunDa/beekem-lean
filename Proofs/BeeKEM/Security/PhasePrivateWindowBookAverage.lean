module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookReduction

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window.Book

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

variable (pn : ∀ z, 0 < N z)
include pn

section

variable (D : Nat → Randomize.Original P bits m q h (Phase.width bits q N B))

theorem raw_charge (S : ∀ z, Sources (P z) Unit) (r : Nat → Nat) (b : Bool) (z k : Nat) :
    mean (fun j : Fin (count r z) ↦ Phase.Auto.charge B q h
      (Randomize.rawTerm (D j.val) S b) z k) =
    Phase.Auto.charge B q h (Randomize.rawTerm (Randomize.raw (count r) D) S b) z k := by
  have valid := Nat.mul_pos (pn z) (Nat.pow_pos (n := bits z*(q z+1)) (by decide : 0 < 2))
  have test := raw_average (Plain.inputs m q h S bits z) (B := B z)
    valid rfl (Private.positive r z) (fun j ↦ D j.val b z k)
    (fun j ↦ 2 * (B z : ℝ) * ((q z+1 : Nat) : ℝ) * h z * Randomize.rawTerm (D j.val) S b z k)
    (fun _ ↦ 0) (fun _ ↦ (zero_add _).symm)
  simp only [mean_zero,zero_add] at test
  exact test

theorem raw_estimate
    (bound : ∀ j, Phase.Auto.Estimate N q h B (a j) (Randomize.rawTerm (D j) S) (u j) (v j)) :
    Phase.Auto.Estimate N q h B (avg (count r) a)
      (Randomize.rawTerm (Randomize.raw (count r) D) S) (avg (count r) u) (avg (count r) v) := by
  intro z k hk
  have ok := Bounds.average (u := count r z) (fun j ↦ bound j.val z k hk)
  rw [raw_charge pn D S r false,raw_charge pn D S r true] at ok
  rw [Private.Ideal.mean_stage]
  exact ok

end

section

variable (D : Nat → Randomize.Derived P bits m q h (Phase.width bits q N B))

theorem flex_charge (S : ∀ z, Sources (P z) Unit) (r : Nat → Nat) (b : Bool) (z k : Nat) :
    mean (fun j : Fin (count r z) ↦ Phase.Auto.charge B q h
      (Randomize.flexTerm (D j.val) S b) z k) =
    Phase.Auto.charge B q h (Randomize.flexTerm (Randomize.flex (count r) D) S b) z k := by
  have valid := Nat.mul_pos (pn z) (Nat.pow_pos (n := bits z*(q z+1)) (by decide : 0 < 2))
  have test := flex_average (Plain.inputs m q h S bits z) (B := B z)
    valid rfl (Private.positive r z) (fun j ↦ D j.val b z k)
    (fun j ↦ 2 * (B z : ℝ) * ((q z+1 : Nat) : ℝ) * h z * Randomize.flexTerm (D j.val) S b z k)
    (fun _ ↦ 0) (fun _ ↦ (zero_add _).symm)
  simp only [mean_zero,zero_add] at test
  exact test

theorem flex_estimate
    (bound : ∀ j, Phase.Auto.Estimate N q h B (a j) (Randomize.flexTerm (D j) S) (u j) (v j)) :
    Phase.Auto.Estimate N q h B (avg (count r) a)
      (Randomize.flexTerm (Randomize.flex (count r) D) S) (avg (count r) u) (avg (count r) v) := by
  intro z k hk
  have ok := Bounds.average (u := count r z) (fun j ↦ bound j.val z k hk)
  rw [flex_charge pn D S r false,flex_charge pn D S r true] at ok
  rw [Private.Ideal.mean_stage]
  exact ok

end

end Proofs.BeeKEM.Security.Live.Phase.Private.Window.Book
