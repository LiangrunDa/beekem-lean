module

public import Proofs.BeeKEM.Security.PhasePrivateSingleTargetFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target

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

open Wide.Select.Common.Pack
open Agreement (Backend resulting)

section One

variable {m q j d : Nat} {R : Type} {i : Choice m q}
    {v : ViewState (User m)} {a : Strategy (User m) R}

theorem Fixed.within (ok : Fixed i j v a) (room : j ≤ i.2.2.2.val → 1 ≤ d) :
    Single.Within a d := by
  induction a generalizing v j d with
  | stop => trivial
  | ask r next ih =>
    rw [Fixed] at ok
    rw [Single.Within]
    have allow : r.cost = 0 ∨ r.cost = 1 ∧ j = i.2.2.2.val := by
      cases r with
      | challenge => exact .inr ⟨rfl,(ok.1 _ _ rfl).2.2.2.2⟩
      | _ => exact .inl rfl
    exact ⟨by omega,fun y ↦ ih y (ok.2 y) (by omega)⟩

theorem Before.once {A : Game.Player (User m) R} (ok : Before i A) : Once A :=
  fun y ↦ (ok y).within (fun _ ↦ le_rfl)

end One

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {A : Original P bits m σ r} {T : Tagged P bits m q σ r} {d : Selectors m q}

theorem RawBefore.once (ok : RawBefore d A) : RawOnce q A :=
  fun z i ↦ (ok z i).once

theorem FlexBefore.once (ok : FlexBefore d T) : FlexOnce T :=
  fun z i t ↦ (ok z i t).once

def factor (m q : Nat → Nat) (z : Nat) :=
  half (q z) * Fintype.card (Choice (m z) (q z))

theorem factor_eq (m q : Nat → Nat) (z : Nat) :
    factor m q z = half (q z) * ((m z+1) * (q z+1)^3) := by
  simp only [factor,Choice,User,Wide.Slot,Fintype.card_prod,Fintype.card_fin,pow_succ,pow_zero,
    one_mul,mul_assoc]

theorem factor_le (m q : Nat → Nat) (z : Nat) :
    factor m q z ≤ 2 * (m z+1) * (q z+1)^4 := by
  rw [factor_eq]
  apply (Nat.mul_le_mul_right _ (down (q z))).trans_eq
  ring

theorem factor_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (factor m q) := by
  have Q := pq.add (PolyBound.const 1)
  unfold factor
  simp only [Choice,User,Wide.Slot,Fintype.card_prod,Fintype.card_fin]
  exact (half_poly pq).mul ((pm.add (PolyBound.const 1)).mul (Q.mul (Q.mul Q)))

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
    ∃ (d : Selectors m q) (τ : Nat → Type) (B : Original P bits m τ (fun _ ↦ 0)),
      RawFast q B ∧ RawBefore d B ∧ ∀ z, rawKI S hh A q z (t z) ≤
        (factor m q z : ℝ≥0∞) * rawKI S hh B q z (t z) := by
  obtain ⟨C,ready,one,le⟩ := Single.raw_reduce A (fun _ ↦ 0) S hh t pb pq pr fee
  obtain ⟨cost,left,valid⟩ := raw_active C one ready
  obtain ⟨d,bd⟩ := Route.raw_bound (routes P bits m q) _ S hh left t
  refine ⟨d,_,_,cost.guard ((fast P bits pm pq).paid d) false,raw_before valid d,fun z ↦ ?_⟩
  rw [factor,Nat.cast_mul,mul_assoc]
  specialize bd z
  rw [raw_ki C S hh one] at bd
  exact (le z).trans (mul_le_mul_right bd _)

theorem flex_reduce (fee : FlexFast T) :
    ∃ (d : Selectors m q) (τ : Nat → Type) (B : Tagged P bits m q τ (fun _ ↦ 0)),
      FlexFast B ∧ FlexBefore d B ∧ ∀ z, flexKI S hh T z (t z) ≤
        (factor m q z : ℝ≥0∞) * flexKI S hh B z (t z) := by
  obtain ⟨C,ready,one,le⟩ := Single.flex_reduce T (fun _ ↦ 0) S hh t pb pq pr fee
  obtain ⟨cost,left,valid⟩ := flex_active C one ready
  obtain ⟨d,bd⟩ := Route.flex_bound (routes P bits m q) _ S hh left t
  refine ⟨d,_,_,cost.guard ((fast P bits pm pq).paid d) false,flex_before valid d,fun z ↦ ?_⟩
  rw [factor,Nat.cast_mul,mul_assoc]
  specialize bd z
  rw [flex_ki C S hh one] at bd
  exact (le z).trans (mul_le_mul_right bd _)

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target
