module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveSheets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Compile (OriginalTests DerivedTests)
open Select.Meter.Actor (DerivedCode originals)
open Route.Meter (RawCert FlexCert)
open Lottery (RawPolicy FlexPolicy)
open Residual (magnitude)

variable {m q h L bits d : Nat → Nat} {P : Nat → Suite} {σ τ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include v pm pq ph pl fixed small room

section OriginalOutput

abbrev RawTests (F : Original P m q h L τ) (d : Nat → Nat)
    (Y : RawPolicy P bits m σ) (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) :=
  OriginalTests S len
    (RawCert (programs (jobs m q L)) (rawCode (jobs m q L) d (engines F)) Y) Y.unit e

variable {F : Original P m q h L τ} {Y : RawPolicy P bits m σ}
    {A : Select.Meter.Actor.Original P bits m σ} (fast : Fast F d)
    (reads : Allowed F d (fun _ _ ↦ ()) S (fun z _ ↦ originals q A z))

include fast reads

theorem raw_one (games : RawTests F d Y S len e)
    (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude
        (residual (paths (series m q L) (policy F d (fun _ _ ↦ ())))
          (spread (series m q L)) hh K e S (fun _ ↦ Data.unchanged)
          (fun z _ ↦ originals q A z)))) ∧
      Reliable m q h hh K e S (originals q A) :=
  Meter.raw_one v pm pq ph pl (fun _ ↦ Nat.succ_pos _) (fun _ ↦ (one_mul _).symm)
    fixed small room (budget F d pm pq pl fast)
    (supported F d _ S _ reads) games base actor

theorem raw_secure (hit : Full F d (fun _ _ ↦ ()) S (fun z _ ↦ originals q A z)
      (fun z ↦ generate (m z) (q z) (h z) (hh z) (K z) (e z))
      (fun _ ↦ Data.unchanged))
    (games : RawTests F d Y S len e)
    (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) :=
  Meter.raw_secure v pm pq ph pl (fun _ ↦ Nat.succ_pos _) (fun _ ↦ (one_mul _).symm)
    fixed small room (budget F d pm pq pl fast)
    (supported F d _ S _ reads) (covers F d _ S _ hit) games base actor

end OriginalOutput

section DerivedOutput

abbrev FlexTests (F : DerivedPlan P m q h L τ) (d : Nat → Nat)
    (Y : FlexPolicy P bits m q σ) (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)
    (enc : ∀ z, (P z).DK → Bits (bits z)) :=
  DerivedTests S len
    (FlexCert (programs (jobs m q L)) (flexCode (jobs m q L) d (engines F)) Y) Y.unit enc

variable {F : DerivedPlan P m q h L τ} {Y : FlexPolicy P bits m q σ}
    {A : DerivedCode P bits m q σ} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z)) (fast : Fast F d)
    (reads : Allowed F d (fun _ ↦ id) S (Select.Meter.Actor.tagged A))

include parse fast reads

theorem flex_one (games : FlexTests F d Y S len enc)
    (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y A) :
    (UniformSmall (Derived.advantage m q h hh K e S (Select.Meter.Actor.tagged A) enc decode) ↔
      UniformSmall (magnitude
        (residual (paths (series m q L) (policy F d (fun _ ↦ id)))
          (spread (series m q L)) hh K e S
          (fun z ↦ Derived.transform (enc z) (decode z)) (Select.Meter.Actor.tagged A)))) ∧
      Derived.Reliable m q h hh K e S (Select.Meter.Actor.tagged A) enc decode :=
  Meter.flex_one v pm pq ph pl (fun _ ↦ Nat.succ_pos _) (fun _ ↦ (one_mul _).symm)
    fixed small room parse (budget F d pm pq pl fast)
    (supported F d _ S _ reads) games base actor

theorem flex_secure (hit : Full F d (fun _ ↦ id) S (Select.Meter.Actor.tagged A)
      (fun z ↦ generate (m z) (q z) (h z) (hh z) (K z) (e z))
      (fun z ↦ Derived.transform (enc z) (decode z)))
    (games : FlexTests F d Y S len enc)
    (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y A) :
    UniformSmall (Derived.advantage m q h hh K e S (Select.Meter.Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Select.Meter.Actor.tagged A) enc decode :=
  Meter.flex_secure v pm pq ph pl (fun _ ↦ Nat.succ_pos _) (fun _ ↦ (one_mul _).symm)
    fixed small room parse (budget F d pm pq pl fast)
    (supported F d _ S _ reads) (covers F d _ S _ hit) games base actor

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet
