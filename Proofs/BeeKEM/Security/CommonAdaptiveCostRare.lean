module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveEndpoint
public import Proofs.BeeKEM.Security.CommonRouteRiskFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Compile (OriginalTests DerivedTests)
open Select.Meter.Actor (DerivedCode originals)
open Route.Meter (Designs Implement RawCert FlexCert)
open Lottery (RawPolicy FlexPolicy)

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

theorem raw_rare (rare : Route.Rare (paths J (policies (tuples d C))) (spread J)
      hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z))
    (games : OriginalTests S len (RawCert (programs V) (rawCode V d C) Y) Y.unit e)
    (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) := by
  have step := raw_one (hh := hh) v pm pq ph pb pos size fixed small room ok supports games base actor
  exact ⟨step.1.mpr (residual_small _ _ _ _ _ _ _ _ rare), step.2⟩

end OriginalOutput

section DerivedOutput

variable {T : Flex P X m q h τ}
    {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (ok : Budget V d T)
    (supports : Supported J (trees d T) S (Select.Meter.Actor.tagged A))

include parse ok supports

theorem flex_rare (rare : Route.Rare (paths J (trees d T)) (spread J)
      hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (Select.Meter.Actor.tagged A))
    (games : DerivedTests S len (FlexCert (programs V) (flexCode V d T) Y) Y.unit enc)
    (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y A) :
    UniformSmall (Derived.advantage m q h hh K e S (Select.Meter.Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Select.Meter.Actor.tagged A) enc decode := by
  have step := flex_one (hh := hh) v pm pq ph pb pos size fixed small room parse ok supports games base actor
  exact ⟨step.1.mpr (residual_small _ _ _ _ _ _ _ _ rare), step.2⟩

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter
