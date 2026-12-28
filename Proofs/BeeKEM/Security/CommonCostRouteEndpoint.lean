module

public import Proofs.BeeKEM.Security.CommonCostRoutePolicy
public import Proofs.BeeKEM.Security.CommonRouteSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Compile (OriginalTests DerivedTests)
open Select.Meter.Actor (DerivedCode originals tagged originals_limit tagged_limit)
open Lottery (RawPolicy FlexPolicy)
open Residual (magnitude)

variable {X : Nat → Type} {m q h L M B bits : Nat → Nat}
    [∀ z, Countable (X z)] {J : Designs X m q L M} {V : Implement J}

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
    {R : Routes P X m q h} (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pb : PolyBound B)
    (pos : ∀ z, 0 < M z) (size : ∀ z, L z = M z * B z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include v pm pq ph pb pos size fixed small room

section OriginalOutput

variable {pick : Originals P X m q h L} {U : Choose pick}
    {Y : RawPolicy P bits m σ} {A : Select.Meter.Actor.Original P bits m σ}
    (ready : RawReady V U) (valid : Valid R J S (fun z _ ↦ originals q A z))
    (choose : ∀ z k, 1 ≤ k → ∀ r, RawMatch (R z k) (branch (J z k) r) (K z) (pick z k r))

include ready valid choose

theorem raw_one (games : OriginalTests S len (RawCert V U Y) Y.unit e)
    (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude
        (residual R J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)))) ∧
      Reliable m q h hh K e S (originals q A) := by
  obtain ⟨a,d,o⟩ := raw_permits hh e fill pad pm pq ph ready Y A base actor
  exact Route.raw_one v pm pq ph pb pos size fixed small (originals_limit q A)
    room valid choose games.independent games.lengths games.nike games.se games.output a d o

theorem raw_secure (complete : Complete R J hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z))
    (games : OriginalTests S len (RawCert V U Y) Y.unit e)
    (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) := by
  obtain ⟨a,d,o⟩ := raw_permits hh e fill pad pm pq ph ready Y A base actor
  exact Route.raw_secure v pm pq ph pb pos size fixed small (originals_limit q A)
    room valid choose complete games.independent games.lengths games.nike games.se games.output a d o

end OriginalOutput

section DerivedOutput

variable {tag : Tagged P X m q h L} {T : ChooseTag tag}
    {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (ready : FlexReady V T) (valid : Valid R J S (tagged A))
    (choose : ∀ z k, 1 ≤ k → ∀ r, FlexMatch (R z k) (branch (J z k) r) (K z) (tag z k r))

include parse ready valid choose

theorem flex_one (games : DerivedTests S len (FlexCert V T Y) Y.unit enc)
    (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y A) :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude
        (residual R J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A)))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  obtain ⟨a,d⟩ := flex_permits hh enc fill pad pm pq ph ready Y A base actor
  exact Route.flex_one parse v pm pq ph pb pos size fixed small (tagged_limit A)
    room valid choose games.uniformKey games.independent games.lengths games.nike games.se a d

theorem flex_secure (complete : Complete R J hh K e S
      (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A))
    (games : DerivedTests S len (FlexCert V T Y) Y.unit enc)
    (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y A) :
    UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  obtain ⟨a,d⟩ := flex_permits hh enc fill pad pm pq ph ready Y A base actor
  exact Route.flex_secure parse v pm pq ph pb pos size fixed small (tagged_limit A)
    room valid choose games.uniformKey complete games.independent games.lengths games.nike games.se a d

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter
