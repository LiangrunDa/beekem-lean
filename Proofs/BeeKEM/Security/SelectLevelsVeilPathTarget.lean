module

public import Proofs.BeeKEM.Security.SelectLevelsVeilPathOne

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

namespace Paths

open Phase.Private.Single
open Phase.Private.Window
open Phase.Private.Window.Sampler.Bucket (half)
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)

open Phase.Private.Single.Target

variable {r : Nat → Nat}
    {A : Phase.Private.Original P bits m σ r} {T : Tagged P bits m q σ r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (S : Setup P bits) (hh : ∀ z, 0 < h z) (t : Nat → Nat)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (pr : PolyBound r)
include pb pm pq pr

theorem raw_reduce (fee : RawFast q A) :
    ∃ (d : Selectors m q) (τ : Nat → Type) (B : Phase.Private.Original P bits m τ (fun _ ↦ 0)),
      RawFast q B ∧ RawBefore d B ∧ RawFrom q A B ∧ ∀ z, rawKI S hh A q z (t z) ≤
        (factor m q z : ℝ≥0∞) * rawKI S hh B q z (t z) := by
  obtain ⟨C,ready,one,paths,le⟩ := raw_one A (fun _ ↦ 0) S hh t pb pq pr fee
  obtain ⟨cost,left,valid⟩ := raw_active C one ready
  obtain ⟨d,bd⟩ := Route.raw_bound (routes P bits m q) _ S hh left t
  refine ⟨d,_,_,cost.guard ((fast P bits pm pq).paid d) false,raw_before valid d,
    (paths.trans (raw_route _ _)).trans (raw_route _ _),fun z ↦ ?_⟩
  rw [factor,Nat.cast_mul,mul_assoc]
  specialize bd z
  rw [Target.raw_ki C S hh one] at bd
  exact (le z).trans (mul_le_mul_right bd _)

theorem flex_reduce (fee : FlexFast T) :
    ∃ (d : Selectors m q) (τ : Nat → Type) (B : Tagged P bits m q τ (fun _ ↦ 0)),
      FlexFast B ∧ FlexBefore d B ∧ FlexFrom T B ∧ ∀ z, flexKI S hh T z (t z) ≤
        (factor m q z : ℝ≥0∞) * flexKI S hh B z (t z) := by
  obtain ⟨C,ready,one,paths,le⟩ := flex_one T (fun _ ↦ 0) S hh t pb pq pr fee
  obtain ⟨cost,left,valid⟩ := flex_active C one ready
  obtain ⟨d,bd⟩ := Route.flex_bound (routes P bits m q) _ S hh left t
  refine ⟨d,_,_,cost.guard ((fast P bits pm pq).paid d) false,flex_before valid d,
    (paths.trans (flex_route _ _)).trans (flex_route _ _),fun z ↦ ?_⟩
  rw [factor,Nat.cast_mul,mul_assoc]
  specialize bd z
  rw [Target.flex_ki C S hh one] at bd
  exact (le z).trans (mul_le_mul_right bd _)

end Paths

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
