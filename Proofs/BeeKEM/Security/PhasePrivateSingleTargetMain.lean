module

public import Proofs.BeeKEM.Security.PhasePrivateSingleTargetBound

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

variable {P : Nat → Suite} {bits m q h r : Nat → Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat)

def RawTest : Prop :=
  ∀ (d : Selectors m q) {σ : Nat → Type} (A : Original P bits m σ (fun _ ↦ 0)),
    RawFast q A → RawBefore d A → UniformSmall (rawKI S hh A q)

def FlexTest : Prop :=
  ∀ (d : Selectors m q) {σ : Nat → Type} (T : Tagged P bits m q σ (fun _ ↦ 0)),
    FlexFast T → FlexBefore d T → UniformSmall (flexKI S hh T)

def RawWin : Prop :=
  ∀ (d : Selectors m q) {σ : Nat → Type} (A : Original P bits m σ (fun _ ↦ 0)),
    RawFast q A → RawBefore d A → UniformSmall (rawExcess S hh A q)

def FlexWin : Prop :=
  ∀ (d : Selectors m q) {σ : Nat → Type} (T : Tagged P bits m q σ (fun _ ↦ 0)),
    FlexFast T → FlexBefore d T → UniformSmall (flexExcess S hh T)

variable {hh S m q}

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pb : PolyBound bits) (pq : PolyBound q)
include pm pb pq

theorem RawTest.all (ok : RawTest hh S m q) (pr : PolyBound r) :
    Binary.Universal.PlainKI hh S m q r := by
  intro σ A active
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply UniformSmall.iff_schedules.mpr
  intro t ht
  obtain ⟨d,τ,B,ready,one,le⟩ := raw_reduce S hh t pb pm pq pr active
  exact (((ok d B ready one).schedule t ht).mul_poly (factor_poly pm pq)).mono le

theorem FlexTest.all (ok : FlexTest hh S m q) (pr : PolyBound r) :
    Binary.Universal.TaggedKI hh S m q r := by
  intro σ T active
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply UniformSmall.iff_schedules.mpr
  intro t ht
  obtain ⟨d,τ,B,ready,one,le⟩ := flex_reduce S hh t pb pm pq pr active
  exact (((ok d B ready one).schedule t ht).mul_poly (factor_poly pm pq)).mono le

theorem raw_ki_iff :
    (∀ {r : Nat → Nat}, PolyBound r → Binary.Universal.PlainKI hh S m q r) ↔
      RawTest hh S m q :=
  ⟨fun ok _ {_} A ready _ ↦ ok (PolyBound.const 0) A ready,fun ok {_} pr ↦ ok.all pm pb pq pr⟩

theorem flex_ki_iff :
    (∀ {r : Nat → Nat}, PolyBound r → Binary.Universal.TaggedKI hh S m q r) ↔
      FlexTest hh S m q :=
  ⟨fun ok _ {_} T ready _ ↦ ok (PolyBound.const 0) T ready,fun ok {_} pr ↦ ok.all pm pb pq pr⟩

variable (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
include ph room small

theorem raw_all : RawAll hh S m q ↔ RawTest hh S m q := by
  refine ⟨fun ok _ {_} A ready _ ↦ (ok (PolyBound.const 0) A ready).1,?_⟩
  intro ok r pr σ A active
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := raw_reliable S hh A pm pq ph room small
  have ki := ok.all pm pb pq pr A active
  exact ⟨ki,rel,raw_score S hh A ki rel⟩

theorem flex_all : FlexAll hh S m q ↔ FlexTest hh S m q := by
  refine ⟨fun ok _ {_} T ready _ ↦ (ok (PolyBound.const 0) T ready).1,?_⟩
  intro ok r pr σ T active
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := flex_reliable S hh T pm pq ph room small
  have ki := ok.all pm pb pq pr T active
  exact ⟨ki,rel,flex_score S hh T ki rel⟩

theorem raw_win : RawAll hh S m q ↔ RawWin hh S m q := by
  refine ⟨fun ok _ {_} A active _ ↦ (ok (PolyBound.const 0) A active).2.2,fun ok ↦ ?_⟩
  apply (raw_all pm pb pq ph room small).mpr
  intro d σ A fee one
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact raw_vote A S hh pq fee fun B cost cut ↦ ok d B cost (one.cut cut)

theorem flex_win : FlexAll hh S m q ↔ FlexWin hh S m q := by
  refine ⟨fun ok _ {_} T active _ ↦ (ok (PolyBound.const 0) T active).2.2,fun ok ↦ ?_⟩
  apply (flex_all pm pb pq ph room small).mpr
  intro d σ T fee one
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact flex_vote T S hh pq fee fun B cost cut ↦ ok d B cost (one.cut cut)

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target
