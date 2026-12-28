module

public import Proofs.BeeKEM.Security.SelectLevelsVeilPathFamily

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

variable {r : Nat → Nat}
    (A : Phase.Private.Original P bits m σ r) (T : Tagged P bits m q σ r) (s : Nat → Nat)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (S : Setup P bits) (hh : ∀ z, 0 < h z)

theorem raw_one (t : Nat → Nat) (pb : PolyBound bits) (pq : PolyBound q)
    (pr : PolyBound r) (active : RawFast q A) :
    ∃ B : Phase.Private.Original P bits m (Single.State P m σ) s, RawFast q B ∧ RawOnce q B ∧ RawFrom q A B ∧
      ∀ z, rawKI S hh A q z (t z) ≤ (half (q z) : ℝ≥0∞) * rawKI S hh B q z (t z) := by
  let C := freeze q t (Single.raw q A)
  have ready : RawFast q C := freeze_raw t _ pq (raw_ready A pb pq pr active)
  have one : RawOnce q C := raw_once_freeze q t _ (raw_once A q)
  obtain ⟨j,le⟩ := pin_raw_ki C s S hh q t
  refine ⟨pin s C j,pin_raw C s j (Extra.poly _ _ pr (coins_poly pb pq)) ready,
    pin_once_raw C s j one,raw_pin s t j,fun z ↦ ?_⟩
  rw [Single.raw_ki A S hh q z (t z)]
  apply mul_le_mul_right
  have eq := raw_actor_cap A q t z
  specialize le z
  unfold rawKI at le
  unfold C at le
  rw [eq] at le
  exact le

theorem flex_one (t : Nat → Nat) (pb : PolyBound bits) (pq : PolyBound q)
    (pr : PolyBound r) (active : FlexFast T) :
    ∃ B : Tagged P bits m q (Single.State P m σ) s, FlexFast B ∧ FlexOnce B ∧ FlexFrom T B ∧
      ∀ z, flexKI S hh T z (t z) ≤ (half (q z) : ℝ≥0∞) * flexKI S hh B z (t z) := by
  let C := freeze q t (Single.flex T)
  have ready : FlexFast C := freeze_flex t _ pq (flex_ready T pb pq pr active)
  have one : FlexOnce C := flex_once_freeze t _ (flex_once T)
  obtain ⟨j,le⟩ := pin_flex_ki C s S hh t
  refine ⟨pin s C j,pin_flex C s j (Extra.poly _ _ pr (coins_poly pb pq)) ready,
    pin_once_flex C s j one,flex_pin s t j,fun z ↦ ?_⟩
  rw [Single.flex_ki T S hh z (t z)]
  apply mul_le_mul_right
  have eq := flex_actor_cap T t z
  specialize le z
  unfold flexKI at le
  unfold C at le
  rw [eq] at le
  exact le

end Paths

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
