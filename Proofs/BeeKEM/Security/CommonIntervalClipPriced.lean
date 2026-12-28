module

public import Proofs.BeeKEM.Security.CommonIntervalClipScore
public import Proofs.BeeKEM.Security.CommonCostAutoRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Select.Meter.Actor (DerivedCode originals)

variable {P : Nat → Suite} {X σ : Nat → Type} {bits m q h L a : Nat → Nat}

abbrev PlainRoutes (P : Nat → Suite) (X : Nat → Type) := Routers P X (fun _ ↦ Unit)
abbrev TagRoutes (P : Nat → Suite) (X : Nat → Type) (bits m q : Nat → Nat) :=
  Routers P X (fun z ↦ Tags (P z) (q z)) bits m q

def plain (B : PlainRoutes P X bits m q) (R : Sheets q L) : Meter.RawPermit P bits m q L :=
  fun _ F ↦ HEq F (kits B R)

def tagged (B : TagRoutes P X bits m q) (R : Sheets q L) : Meter.FlexPermit P bits m q L :=
  fun _ F ↦ HEq F (kits B R)

variable [∀ z, Countable (X z)]
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {S : ∀ z, Sources (P z) Unit}
    {len : ∀ z, (P z).SK → Nat}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include v pm pq ph pl fixed small room

section OriginalOutput

variable {Y : RawPolicy P bits m σ} {A : Select.Meter.Actor.Original P bits m σ}
    {B : PlainRoutes P X bits m q} {R : Sheets q L}

local notation "Z" => originals q A

theorem raw (ready : Ready B)
    (rare : ExceptionsRare (lift (Meter.scheme (kits B R))) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ Z z))
    (G : Meter.RawSingle hh (plain B R) Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) :
    UniformSmall (advantage m q h hh K e S Z) ∧ Reliable m q h hh K e S Z ∧
      UniformSmall (Growth.rawExcess m q h hh K e S Z) :=
  Meter.raw_rare (B := kits B R) v pm pq ph pl fixed small room rare G base actor HEq.rfl
    (fast pm pq ready R)

theorem raw_dense (ready : Ready B) (table : ∀ z, Enough (a z) (R z))
    (rich : Sparse (lift (full B)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ Z z) a)
    (G : Meter.RawSingle hh (plain B R) Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) :
    UniformSmall (advantage m q h hh K e S Z) ∧ Reliable m q h hh K e S Z ∧
      UniformSmall (Growth.rawExcess m q h hh K e S Z) :=
  raw v pm pq ph pl fixed small room ready ((Covers.table B table).lift.rare rich) G base actor

end OriginalOutput

section DerivedOutput

variable {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {B : TagRoutes P X bits m q} {R : Sheets q L}

local notation "Z" => Select.Meter.Actor.tagged A

theorem flex (ready : Ready B) (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (rare : ExceptionsRare (Meter.scheme (kits B R)) hh K e S
      (fun z ↦ Derived.transform (enc z) (decode z)) Z)
    (G : Meter.FlexSingle hh (tagged B R) Y S len enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y A) :
    UniformSmall (Derived.advantage m q h hh K e S Z enc decode) ∧
      Derived.Reliable m q h hh K e S Z enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S Z enc decode) :=
  Meter.flex_rare (C := kits B R) v pm pq ph pl fixed small room parse rare G base actor HEq.rfl
    (fast pm pq ready R)

theorem flex_dense (ready : Ready B) (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (table : ∀ z, Enough (a z) (R z))
    (rich : Sparse (full B) hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) Z a)
    (G : Meter.FlexSingle hh (tagged B R) Y S len enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y A) :
    UniformSmall (Derived.advantage m q h hh K e S Z enc decode) ∧
      Derived.Reliable m q h hh K e S Z enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S Z enc decode) :=
  flex v pm pq ph pl fixed small room ready parse ((Covers.table B table).rare rich) G base actor

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared
