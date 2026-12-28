module

public import Proofs.BeeKEM.Security.PhasePrivateSingleRouteFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Route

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

theorem choose_part {J : Type} [Fintype J] [Nonempty J] (a : J → ℝ) :
    ∃ i, |∑ j, a j| ≤ (Fintype.card J : ℝ) * |a i| := by
  obtain ⟨i,_,le⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |a j|) Finset.univ_nonempty
  refine ⟨i,(Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun j hj ↦ le j hj))

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ X I : Nat → Type}
    {F : Plans P bits m X I}

section

variable [∀ z, DecidableEq (I z)] [∀ z, Fintype (I z)]

structure Fast (q : Nat → Nat) (F : Plans P bits m X I) : Prop where
  poly : PolyBound (fun z ↦ Fintype.card (I z))
  paid : ∀ d : (∀ z, I z), Affordable q (policies F d)

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (q : Nat → Nat) (F : Plans P bits m X I)

def RawTest : Prop :=
  ∀ (d : ∀ z, I z) {σ : Nat → Type} (A : Original P bits m σ (fun _ ↦ 0)),
    RawFast q A → RawOnce q A → RawLocked F d q A → UniformSmall (rawKI S hh A q)

def FlexTest : Prop :=
  ∀ (d : ∀ z, I z) {σ : Nat → Type} (T : Tagged P bits m q σ (fun _ ↦ 0)),
    FlexFast T → FlexOnce T → FlexLocked F d T → UniformSmall (flexKI S hh T)

variable {hh S q F}
    [∀ z, DecidableEq (I z)] [∀ z, Fintype (I z)] [∀ z, Nonempty (I z)]

section

variable [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_bound (F : Plans P bits m X I) (A : Original P bits m σ r)
    (S : Setup P bits) (hh : ∀ z, 0 < h z) (one : RawOnce q A) (t : Nat → Nat) :
    ∃ d, ∀ z, rawKI S hh A q z (t z) ≤
      (Fintype.card (I z) : ℝ≥0∞) * rawKI S hh (raw F d q A) q z (t z) := by
  choose d le using fun z ↦ choose_part (partRaw F A S hh q z (t z))
  refine ⟨d,fun z ↦ ?_⟩
  rw [raw_eq,raw_eq,magnitude,magnitude,raw_sum F A S hh one,raw_part]
  have ok := ENNReal.ofReal_le_ofReal (le z)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast] at ok
  exact ok

theorem flex_bound (F : Plans P bits m X I) (T : Tagged P bits m q σ r)
    (S : Setup P bits) (hh : ∀ z, 0 < h z) (one : FlexOnce T) (t : Nat → Nat) :
    ∃ d, ∀ z, flexKI S hh T z (t z) ≤
      (Fintype.card (I z) : ℝ≥0∞) * flexKI S hh (flex F d T) z (t z) := by
  choose d le using fun z ↦ choose_part (partFlex F T S hh z (t z))
  refine ⟨d,fun z ↦ ?_⟩
  rw [flex_eq,flex_eq,magnitude,magnitude,flex_sum F T S hh one,flex_part]
  have ok := ENNReal.ofReal_le_ofReal (le z)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast] at ok
  exact ok

end

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (fast : Fast q F)
include fast

theorem raw_iff :
    Single.Plain hh S m q (fun _ ↦ 0) ↔ RawTest hh S q F := by
  refine ⟨fun ok _ {_} A active one _ ↦ ok A active one,?_⟩
  intro ok σ A active one
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply UniformSmall.iff_schedules.mpr
  intro t ht
  obtain ⟨d,le⟩ := raw_bound F A S hh one t
  have good := ok d (raw F d q A) (active.guard (fast.paid d) false)
    (raw_once F A d one) (raw_locked F A d q)
  exact ((good.schedule t ht).mul_poly fast.poly).mono le

theorem flex_iff :
    Single.DerivedOnly hh S m q (fun _ ↦ 0) ↔ FlexTest hh S q F := by
  refine ⟨fun ok _ {_} T active one _ ↦ ok T active one,?_⟩
  intro ok σ T active one
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply UniformSmall.iff_schedules.mpr
  intro t ht
  obtain ⟨d,le⟩ := flex_bound F T S hh one t
  have good := ok d (flex F d T) (active.guard (fast.paid d) false)
    (flex_once F T d one) (flex_locked F T d)
  exact ((good.schedule t ht).mul_poly fast.poly).mono le

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Route
