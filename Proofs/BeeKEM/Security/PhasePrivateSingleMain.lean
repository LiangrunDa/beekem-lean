module

public import Proofs.BeeKEM.Security.PhasePrivateSingleReduce
public import Proofs.BeeKEM.Security.PhasePrivateMain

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q s : Nat → Nat)

def Plain : Prop :=
  ∀ {σ : Nat → Type} (A : Original P bits m σ s), RawFast q A → RawOnce q A →
    UniformSmall (rawKI S hh A q)

def DerivedOnly : Prop :=
  ∀ {σ : Nat → Type} (T : Tagged P bits m q σ s), FlexFast T → FlexOnce T →
    UniformSmall (flexKI S hh T)

def RawAll : Prop :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type} (A : Original P bits m σ r),
    RawFast q A → RawSecure hh S A q

def FlexAll : Prop :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r),
    FlexFast T → FlexSecure hh S T

variable {hh S m q s}

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pb : PolyBound bits) (pq : PolyBound q)
include pb pq

theorem Plain.all (ok : Plain hh S m q s) (pr : PolyBound r) :
    Binary.Universal.PlainKI hh S m q r := by
  intro σ A active
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply UniformSmall.iff_schedules.mpr
  intro t ht
  obtain ⟨B,ready,one,le⟩ := raw_reduce A s S hh t pb pq pr active
  exact (((ok B ready one).schedule t ht).mul_poly (half_poly pq)).mono le

theorem DerivedOnly.all (ok : DerivedOnly hh S m q s) (pr : PolyBound r) :
    Binary.Universal.TaggedKI hh S m q r := by
  intro σ T active
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply UniformSmall.iff_schedules.mpr
  intro t ht
  obtain ⟨B,ready,one,le⟩ := flex_reduce T s S hh t pb pq pr active
  exact (((ok B ready one).schedule t ht).mul_poly (half_poly pq)).mono le

theorem raw_iff (pr : PolyBound r) : Binary.Universal.PlainKI hh S m q r ↔ Plain hh S m q r :=
  ⟨fun ok {_} A ready _ ↦ ok A ready,fun ok ↦ ok.all pb pq pr⟩

theorem flex_iff (pr : PolyBound r) : Binary.Universal.TaggedKI hh S m q r ↔ DerivedOnly hh S m q r :=
  ⟨fun ok {_} T ready _ ↦ ok T ready,fun ok ↦ ok.all pb pq pr⟩

theorem raw_ki_iff :
    (∀ {r : Nat → Nat}, PolyBound r → Binary.Universal.PlainKI hh S m q r) ↔
      Plain hh S m q (fun _ ↦ 0) :=
  ⟨fun ok {_} A ready _ ↦ ok (PolyBound.const 0) A ready,fun ok {_} pr ↦ ok.all pb pq pr⟩

theorem flex_ki_iff :
    (∀ {r : Nat → Nat}, PolyBound r → Binary.Universal.TaggedKI hh S m q r) ↔
      DerivedOnly hh S m q (fun _ ↦ 0) :=
  ⟨fun ok {_} T ready _ ↦ ok (PolyBound.const 0) T ready,fun ok {_} pr ↦ ok.all pb pq pr⟩

variable (pm : PolyBound m) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
include pm ph room small

theorem raw_all : RawAll hh S m q ↔ Plain hh S m q (fun _ ↦ 0) := by
  refine ⟨fun ok {_} A ready _ ↦ (ok (PolyBound.const 0) A ready).1,?_⟩
  intro ok r pr σ A active
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := raw_reliable S hh A pm pq ph room small
  have ki := ok.all pb pq pr A active
  exact ⟨ki,rel,raw_score S hh A ki rel⟩

theorem flex_all : FlexAll hh S m q ↔ DerivedOnly hh S m q (fun _ ↦ 0) := by
  refine ⟨fun ok {_} T ready _ ↦ (ok (PolyBound.const 0) T ready).1,?_⟩
  intro ok r pr σ T active
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := flex_reliable S hh T pm pq ph room small
  have ki := ok.all pb pq pr T active
  exact ⟨ki,rel,flex_score S hh T ki rel⟩

end Proofs.BeeKEM.Security.Live.Phase.Private.Single
