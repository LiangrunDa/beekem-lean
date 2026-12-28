module

public import Proofs.BeeKEM.Security.PhasePrivateSinglePin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

variable {P : Nat → Suite} {bits m q h r N : Nat → Nat} {σ : Nat → Type}

variable (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Binary.Universal (freeze freeze_raw freeze_flex)
variable (s : Nat → Nat)

theorem raw_cap (q : Nat → Nat) (z k : Nat) :
    raw q A (clipped q z k) z = raw q A k z := by
  funext i
  simp only [raw, Phase.Meter.staged,clipped,cap,min_assoc,min_self]

theorem flex_cap (z k : Nat) :
    flex T (clipped q z k) z = flex T k z := by
  funext i
  simp only [flex, Phase.Meter.marked,clipped,cap,min_assoc,min_self]

theorem raw_actor_cap (q t : Nat → Nat) (z : Nat) :
    rawActor (freeze q t (raw q A)) q z = rawActor (raw q A (t z)) q z := by
  rw [Binary.Universal.rawActor_eq]
  unfold rawActor actor read
  rw [raw_cap]

theorem flex_actor_cap (t : Nat → Nat) (z : Nat) :
    flexActor (freeze q t (flex T)) z = flexActor (flex T (t z)) z := by
  rw [Binary.Universal.flexActor_eq]
  unfold flexActor actor read
  rw [flex_cap]

theorem raw_once_freeze (q t : Nat → Nat) (B : Nat → Original P bits m σ r)
    (ok : ∀ k, RawOnce q (B k)) : RawOnce q (freeze q t B) :=
  fun z i ↦ ok (clipped q z (t z)) z i

theorem flex_once_freeze (t : Nat → Nat) (B : Nat → Tagged P bits m q σ r)
    (ok : ∀ k, FlexOnce (B k)) : FlexOnce (freeze q t B) :=
  fun z i tags ↦ ok (clipped q z (t z)) z i tags

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (S : Setup P bits) (hh : ∀ z, 0 < h z)

theorem raw_reduce (t : Nat → Nat) (pb : PolyBound bits) (pq : PolyBound q)
    (pr : PolyBound r) (active : RawFast q A) :
    ∃ B : Original P bits m (State P m σ) s, RawFast q B ∧ RawOnce q B ∧
      ∀ z, rawKI S hh A q z (t z) ≤ (half (q z) : ℝ≥0∞) * rawKI S hh B q z (t z) := by
  let C := freeze q t (raw q A)
  have ready : RawFast q C := freeze_raw t _ pq (raw_ready A pb pq pr active)
  have one : RawOnce q C := raw_once_freeze q t _ (raw_once A q)
  obtain ⟨j,le⟩ := pin_raw_ki C s S hh q t
  refine ⟨pin s C j,pin_raw C s j (Extra.poly _ _ pr (coins_poly pb pq)) ready,
    pin_once_raw C s j one,fun z ↦ ?_⟩
  rw [raw_ki A S hh q z (t z)]
  apply mul_le_mul_right
  have eq := raw_actor_cap A q t z
  specialize le z
  unfold rawKI at le
  unfold C at le
  rw [eq] at le
  exact le

theorem flex_reduce (t : Nat → Nat) (pb : PolyBound bits) (pq : PolyBound q)
    (pr : PolyBound r) (active : FlexFast T) :
    ∃ B : Tagged P bits m q (State P m σ) s, FlexFast B ∧ FlexOnce B ∧
      ∀ z, flexKI S hh T z (t z) ≤ (half (q z) : ℝ≥0∞) * flexKI S hh B z (t z) := by
  let C := freeze q t (flex T)
  have ready : FlexFast C := freeze_flex t _ pq (flex_ready T pb pq pr active)
  have one : FlexOnce C := flex_once_freeze t _ (flex_once T)
  obtain ⟨j,le⟩ := pin_flex_ki C s S hh t
  refine ⟨pin s C j,pin_flex C s j (Extra.poly _ _ pr (coins_poly pb pq)) ready,
    pin_once_flex C s j one,fun z ↦ ?_⟩
  rw [flex_ki T S hh z (t z)]
  apply mul_le_mul_right
  have eq := flex_actor_cap T t z
  specialize le z
  unfold flexKI at le
  unfold C at le
  rw [eq] at le
  exact le

end Proofs.BeeKEM.Security.Live.Phase.Private.Single
