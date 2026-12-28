module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Compile (OriginalTests DerivedTests)
open Select.Meter.Actor (DerivedCode originals)
open Route.Meter (Designs Implement RawCert FlexCert)
open Lottery (RawPolicy FlexPolicy)
open Residual (magnitude)

variable {X : Nat → Type} {m q h L M B bits d : Nat → Nat}
    [∀ z, Countable (X z)] {J : Designs X m q L M} {V : Implement J}

variable {P : Nat → Suite} {σ τ : Nat → Type}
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
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pb : PolyBound B)
    (pos : ∀ z, 0 < M z) (size : ∀ z, L z = M z * B z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include v pm pq ph pb pos size fixed small room

section OriginalOutput

variable {C : Raw P X m q h τ}
    {Y : RawPolicy P bits m σ} {A : Select.Meter.Actor.Original P bits m σ}
    (ok : Budget V d C)
    (supports : Supported J (policies (tuples d C)) S (fun z _ ↦ originals q A z))

include ok supports

theorem raw_one
    (games : OriginalTests S len (RawCert (programs V) (rawCode V d C) Y) Y.unit e)
    (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude
        (residual (paths J (policies (tuples d C))) (spread J)
          hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)))) ∧
      Reliable m q h hh K e S (originals q A) :=
  Route.Meter.raw_one v pm pq ph pb pos size fixed small room (raw_ready ph ok)
    (valid supports) (raw_choice J (tuples d C) K) games base actor

theorem raw_secure (covers : ∀ z k, 1 ≤ k →
      Covers (J z k) (policies (tuples d C) z k) (S z) (fun _ ↦ originals q A z)
        (generate (m z) (q z) (h z) (hh z) (K z) (e z)) Data.unchanged)
    (games : OriginalTests S len (RawCert (programs V) (rawCode V d C) Y) Y.unit e)
    (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) :=
  Route.Meter.raw_secure v pm pq ph pb pos size fixed small room (raw_ready ph ok)
    (valid supports) (raw_choice J (tuples d C) K) (complete covers) games base actor

end OriginalOutput

section DerivedOutput

variable {T : Flex P X m q h τ}
    {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (ok : Budget V d T)
    (supports : Supported J (trees d T) S (Select.Meter.Actor.tagged A))

include parse ok supports

theorem flex_one
    (games : DerivedTests S len (FlexCert (programs V) (flexCode V d T) Y) Y.unit enc)
    (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y A) :
    (UniformSmall (Derived.advantage m q h hh K e S (Select.Meter.Actor.tagged A) enc decode) ↔
      UniformSmall (magnitude
        (residual (paths J (trees d T)) (spread J) hh K e S
          (fun z ↦ Derived.transform (enc z) (decode z)) (Select.Meter.Actor.tagged A)))) ∧
      Derived.Reliable m q h hh K e S (Select.Meter.Actor.tagged A) enc decode :=
  Route.Meter.flex_one v pm pq ph pb pos size fixed small room parse (flex_ready pq ph ok)
    (valid supports) (flex_choice J (trees d T) K) games base actor

theorem flex_secure (covers : ∀ z k, 1 ≤ k →
      Covers (J z k) (trees d T z k) (S z) (Select.Meter.Actor.tagged A z)
        (generate (m z) (q z) (h z) (hh z) (K z) (e z))
        (Derived.transform (enc z) (decode z)))
    (games : DerivedTests S len (FlexCert (programs V) (flexCode V d T) Y) Y.unit enc)
    (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y A) :
    UniformSmall (Derived.advantage m q h hh K e S (Select.Meter.Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Select.Meter.Actor.tagged A) enc decode :=
  Route.Meter.flex_secure v pm pq ph pb pos size fixed small room parse (flex_ready pq ph ok)
    (valid supports) (flex_choice J (trees d T) K) (complete covers) games base actor

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter
