module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptGap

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

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Automatic

open Forecast (expanded longer upper)
open Cost (Tick)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits}
variable {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}
    {B : WithTags P bits m q σ} {C : WithoutTags P bits m σ}
    (p : Masks m) (pm : PolyBound m) (pq : PolyBound q)

include pq in
theorem flex_check (one : FlexAt S p q) (fast : FlexFast T) (shape : ∀ z ids, Instant.Strict (p z) (flexPlayer T 0 z ids)) :
    Negligible (fun z ↦ flexKI S (Varying.positive q) T z 1) := by
  have tiny := one _ (flex_cost pq fast)
  rwa [funext (flex_receive S p shape)] at tiny

include pm in
theorem flex_close (one : Immediate.FlexCheck S m (expanded m q)) : FlexAt S p q := by
  intro σ B fast
  have tiny := one _ (flex_fast p pm fast) ⟨p,flex_strict p⟩
  rwa [funext (flex_replay S p B)]

include pq in
theorem flex_one (one : FlexCheck S m q) : Immediate.FlexCheck S m q := by
  rintro σ T fast ⟨mask,shape⟩
  exact flex_check mask pq (one mask) fast shape

include pm in
theorem flex_iff :
    (∀ q : Nat → Nat, PolyBound q → Immediate.FlexCheck S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexCheck S m q :=
  ⟨fun all q pq p ↦ flex_close p pm (all (expanded m q) (Forecast.poly pm pq)),
    fun all q pq ↦ flex_one pq (all q pq)⟩

include pq in
theorem raw_check (one : RawAt S p q) (fast : RawFast q A) (shape : ∀ z, Instant.Strict (p z) (rawPlayer q A 0 z)) :
    Negligible (fun z ↦ rawKI S (Varying.positive q) A q z 1) := by
  have tiny := one _ (raw_cost pq fast)
  rwa [funext (raw_receive S p shape)] at tiny

include pm in
theorem raw_close (one : Immediate.RawCheck S m (expanded m q)) : RawAt S p q := by
  intro σ C fast
  have tiny := one _ (raw_fast p pm fast) ⟨p,raw_strict p⟩
  rwa [funext (raw_replay S p C)]

include pq in
theorem raw_one (one : RawCheck S m q) : Immediate.RawCheck S m q := by
  rintro σ A fast ⟨mask,shape⟩
  exact raw_check mask pq (one mask) fast shape

include pm in
theorem raw_iff :
    (∀ q : Nat → Nat, PolyBound q → Immediate.RawCheck S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → RawCheck S m q :=
  ⟨fun all q pq p ↦ raw_close p pm (all (expanded m q) (Forecast.poly pm pq)),
    fun all q pq ↦ raw_one pq (all q pq)⟩

end Automatic

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
