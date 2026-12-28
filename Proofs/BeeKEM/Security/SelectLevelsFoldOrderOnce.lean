module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderFocus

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

include pb pq pr

theorem Flex.once (ok : Flex p T) (fee : FlexFast T) :
    ∃ C : Tagged P bits m q (Single.State P m σ) (fun _ ↦ 0),
      FlexFast C ∧ FlexOnce C ∧ Flex p C ∧
      ∀ z, flexKI S hh T z k ≤ (half (q z) : ℝ≥0∞) * flexKI S hh C z k := by
  let B := Single.flex T k
  obtain ⟨j,le⟩ := pin_flex_ki B (fun _ ↦ 0) S hh (fun _ ↦ k)
  have poly := Window.Extra.poly _ _ pr (coins_poly pb pq)
  refine ⟨Single.pin (fun _ ↦ 0) B j,
    pin_flex B _ j poly (flex_fast_at pb pq pr fee k),
    pin_once_flex B _ j (Single.flex_once T k),(ok.stage k).pin _ j,fun z ↦ ?_⟩
  rw [Single.flex_ki T S hh z k]
  exact mul_le_mul_right (le z) _

theorem Raw.once (ok : Raw p q A) (fee : RawFast q A) :
    ∃ C : Phase.Private.Original P bits m (Single.State P m σ) (fun _ ↦ 0),
      RawFast q C ∧ RawOnce q C ∧ Raw p q C ∧
      ∀ z, rawKI S hh A q z k ≤ (half (q z) : ℝ≥0∞) * rawKI S hh C q z k := by
  let B := Single.raw q A k
  obtain ⟨j,le⟩ := pin_raw_ki B (fun _ ↦ 0) S hh q (fun _ ↦ k)
  have poly := Window.Extra.poly _ _ pr (coins_poly pb pq)
  refine ⟨Single.pin (fun _ ↦ 0) B j,
    pin_raw B _ j poly (raw_fast_at pb pq pr fee k),
    pin_once_raw B _ j (Single.raw_once A q k),(ok.stage k).pin _ j,fun z ↦ ?_⟩
  rw [Single.raw_ki A S hh q z k]
  exact mul_le_mul_right (le z) _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
