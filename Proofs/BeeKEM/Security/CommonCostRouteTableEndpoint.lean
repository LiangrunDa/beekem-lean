module

public import Proofs.BeeKEM.Security.CommonCostRouteTableFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Compile (OriginalTests DerivedTests)
open Select.Meter.Actor (DerivedCode originals tagged)
open Lottery (RawPolicy FlexPolicy)
open Residual (magnitude)

variable {m q h L s bits : Nat → Nat}
variable {P : Nat → Suite} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (ps : PolyBound s)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include v pm pq ph pl ps fixed small room

namespace KeyTable

variable {Y : RawPolicy P bits m σ} {A : Select.Meter.Actor.Original P bits m σ}
    (C : Family m q L s)
    (games : OriginalTests S len (RawCert (menuCode C P) (choose C P h) Y) Y.unit e)
    (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A)

include games base actor

theorem equivalent :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (residual (routes P m q h) (casesAt C P) hh K e S
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)))) ∧
      Reliable m q h hh K e S (originals q A) :=
  Meter.raw_one (M := fun _ ↦ 1) v pm pq ph pl (fun _ ↦ Nat.one_pos) (fun _ ↦ (one_mul _).symm)
    fixed small room (ready C P h pm pq pl ps) (valid C h S (fun z _ ↦ originals q A z))
    (agreement C K h) games base actor

theorem secure (complete : Complete (routes P m q h) (casesAt C P) hh K e S
      (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) :=
  Meter.raw_secure (M := fun _ ↦ 1) v pm pq ph pl (fun _ ↦ Nat.one_pos) (fun _ ↦ (one_mul _).symm)
    fixed small room (ready C P h pm pq pl ps) (valid C h S (fun z _ ↦ originals q A z))
    (agreement C K h) complete games base actor

end KeyTable

namespace HeaderTable

variable {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (C : Family m q L s)
    (games : DerivedTests S len (FlexCert (menuCode C P) (choose C P h) Y) Y.unit enc)
    (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y A)

include parse games base actor

theorem equivalent :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude (residual (routes P m q h) (casesAt C P) hh K e S
        (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A)))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode :=
  Meter.flex_one (M := fun _ ↦ 1) v pm pq ph pl (fun _ ↦ Nat.one_pos) (fun _ ↦ (one_mul _).symm)
    fixed small room parse (ready C P h pm pq pl ps) (valid C h S (tagged A))
    (agreement C K h) games base actor

theorem secure (complete : Complete (routes P m q h) (casesAt C P) hh K e S
      (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A)) :
    UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode :=
  Meter.flex_secure (M := fun _ ↦ 1) v pm pq ph pl (fun _ ↦ Nat.one_pos) (fun _ ↦ (one_mul _).symm)
    fixed small room parse (ready C P h pm pq pl ps) (valid C h S (tagged A))
    (agreement C K h) complete games base actor

end HeaderTable

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter
