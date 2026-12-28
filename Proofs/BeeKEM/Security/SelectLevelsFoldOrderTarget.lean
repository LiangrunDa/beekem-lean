module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderOnce

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

variable {p : Flags m} {T : Tagged P bits m q σ r}
    {A : Phase.Private.Original P bits m σ r}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]

variable {S : Setup P bits} {hh : ∀ z, 0 < h z} (pb : PolyBound bits)
    (pm : PolyBound m) (pq : PolyBound q) (pr : PolyBound r) (k : Nat)

include pb pm pq pr

theorem Flex.target (ok : Flex p T) (fee : FlexFast T) :
    ∃ B : FlexCase P bits m q, Flex p B.player ∧
      ∀ z, flexKI S hh T z k ≤ (Target.factor m q z : ℝ≥0∞) * flexKI S hh B.player z k := by
  obtain ⟨C,fast,one,rule,le⟩ := ok.once (S := S) (hh := hh) pb pq pr k fee
  obtain ⟨cost,left,valid⟩ := Target.flex_active C one fast
  obtain ⟨d,bd⟩ := Route.flex_bound (Target.routes P bits m q) _ S hh left (fun _ ↦ k)
  refine ⟨⟨_,d,_,cost.guard ((Target.fast P bits pm pq).paid d) false,
    Target.flex_before valid d⟩,rule.focus d,fun z ↦ ?_⟩
  rw [Target.factor,Nat.cast_mul,mul_assoc]
  specialize bd z
  rw [Target.flex_ki C S hh one] at bd
  exact (le z).trans (mul_le_mul_right bd _)

theorem Raw.target (ok : Raw p q A) (fee : RawFast q A) :
    ∃ B : RawCase P bits m q, Raw p q B.player ∧
      ∀ z, rawKI S hh A q z k ≤ (Target.factor m q z : ℝ≥0∞) * rawKI S hh B.player q z k := by
  obtain ⟨C,fast,one,rule,le⟩ := ok.once (S := S) (hh := hh) pb pq pr k fee
  obtain ⟨cost,left,valid⟩ := Target.raw_active C one fast
  obtain ⟨d,bd⟩ := Route.raw_bound (Target.routes P bits m q) _ S hh left (fun _ ↦ k)
  refine ⟨⟨_,d,_,cost.guard ((Target.fast P bits pm pq).paid d) false,
    Target.raw_before valid d⟩,rule.focus d,fun z ↦ ?_⟩
  rw [Target.factor,Nat.cast_mul,mul_assoc]
  specialize bd z
  rw [Target.raw_ki C S hh one] at bd
  exact (le z).trans (mul_le_mul_right bd _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
