module

public import Proofs.BeeKEM.Security.PhaseCostCyclesMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Cycles.Series.Meter

open IdealSecret Wide Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Compile (Source Catalog Builders BuildTime)
open Cycles.Meter (Memory)
open Batch.Path
open Wide.Select.Lottery (RawPolicy FlexPolicy)
open scoped ENNReal

variable {P : Nat → Suite} {n l r d : Nat → Nat}

inductive RawSource (P : Nat → Suite) (n l r d : Nat → Nat) :
    Auto.Meter.RawPermit P (positive n) (people l) (queries l r d) (slots l r d) (slots l r d) where
  | tests : RawSource P n l r d _ (parts l r d) (Auto.Meter.next (queries l r d))
      (rawKits P n l r d)

inductive FlexSource (P : Nat → Suite) (n l r d : Nat → Nat) :
    Auto.Meter.FlexPermit P (positive n) (people l) (queries l r d) (slots l r d) (slots l r d) where
  | tests : FlexSource P n l r d _ (parts l r d) (Auto.Meter.next (queries l r d))
      (flexKits P n l r d)

variable {unit : Nat → Nat} (pu : PolyBound unit)
    (l r d : Nat → Nat) (e : ∀ z, (P z).SK ↪ Bits (positive n z))
    (enc : ∀ z, (P z).DK → Bits (positive n z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (positive n z))

def original : RawPolicy P (positive n) (people l) (fun z ↦ Memory (l z)) where
  unit := unit
  poly := pu
  base e' f p := e' = e ∧ f = fill ∧ p = pad
  player A := A = plain P n l r d

def exported :
    FlexPolicy P (positive n) (people l) (queries l r d) (fun z ↦ Memory (l z)) where
  unit := unit
  poly := pu
  base enc' f p := enc' = enc ∧ f = fill ∧ p = pad
  player B := B = derived P n l r d

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)

abbrev RawSecurity :=
  Auto.Meter.RawGames (levels l r d) (RawSource P n l r d)
    (original pu l r d e fill pad) false S len e

abbrev FlexSecurity :=
  Auto.Meter.FlexGames (levels l r d) (FlexSource P n l r d)
    (exported pu l r d enc fill pad) false S len enc

variable {S len l r d e enc fill pad pu}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞} {decode : ∀ z, Bits (positive n z) → (P z).SK}
    (v : Dual.Consistent K S) (pn : PolyBound n) (pl : PolyBound l) (pr : PolyBound r) (pd : PolyBound d)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

local notation "m" => people l
local notation "Q" => queries l r d
local notation "h" => levels l r d
local notation "hh" => depth l r d
local notation "N" => slots l r d
local notation "J" => parts l r d
local notation "A" => family P n l r d
local notation "B" => tagged P n l r d

include v pn pl pr pd fixed small

theorem raw_secure (G : RawSecurity pu l r d e fill pad S len) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |rawRate K e S l r d z k true - curve (r z) (d z) k|) ∧
      Reliable m Q h hh K e S A ∧ UniformSmall (Growth.rawExcess m Q h hh K e S A) :=
  raw_main v pn pl pr pd fixed small G (fill := fill) (pad := pad)
    ⟨rfl,rfl,rfl⟩ rfl .tests

theorem flex_secure (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexSecurity pu l r d enc fill pad S len) :
    UniformSmall (fun z k ↦ ENNReal.ofReal
      |flexRate K e S l r d enc decode z k true - curve (r z) (d z) k|) ∧
      Derived.Reliable m Q h hh K e S B enc decode ∧
      UniformSmall (Growth.flexExcess m Q h hh K e S B enc decode) :=
  flex_main v pn pl pr pd fixed small G (fill := fill) (pad := pad)
    ⟨rfl,rfl,rfl⟩ rfl .tests parse

end Proofs.BeeKEM.Security.Live.Phase.Cycles.Series.Meter
