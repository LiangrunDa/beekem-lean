module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsPermit
public import Proofs.BeeKEM.Security.PhaseCostCyclesGames

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Rows

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m d : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {s : View} {rs : List Nat}

variable {P : Nat → Suite} {n m q l r d h : Nat → Nat}

open MeasureTheory Batch.Path
open scoped ENNReal

open Common.Pack.Meter (Bundle)
open Cycles.Series (people queries levels depth rawRate flexRate family tagged)

inductive Single (l r d : Nat → Nat) :
    Bundle.Class (people l) (queries l r d) (fun _ ↦ 1) where
  | test : Single l r d (fixed l r d) (code l r d)

variable {unit : Nat → Nat} (pu : PolyBound unit)
    (l r d : Nat → Nat) (e : ∀ z, (P z).SK ↪ Bits (positive n z))
    (enc : ∀ z, (P z).DK → Bits (positive n z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (positive n z))
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)

abbrev RawSecurity :=
  Bundle.RawGames (levels l r d) (Single l r d)
    (Series.Meter.original pu l r d e fill pad) S len e

abbrev FlexSecurity :=
  Bundle.FlexGames (levels l r d) (Single l r d)
    (Series.Meter.exported pu l r d enc fill pad) S len e enc

variable {S len l r d e enc fill pad pu}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞} {decode : ∀ z, Bits (positive n z) → (P z).SK}
    (v : Dual.Consistent K S) (pn : PolyBound n) (pl : PolyBound l) (pr : PolyBound r) (pd : PolyBound d)
    (error : Dual.Fixed S ε) (small : Negligible ε)

local notation "M" => people l
local notation "Q" => queries l r d
local notation "H" => levels l r d
local notation "hh" => depth l r d
local notation "A" => family P n l r d
local notation "B" => tagged P n l r d

include v pn pl pr pd error small

theorem raw_secure (G : RawSecurity pu l r d e fill pad S len) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |rawRate K e S l r d z k true - curve (r z) (d z) k|) ∧
      Reliable M Q H hh K e S A ∧ UniformSmall (Growth.rawExcess M Q H hh K e S A) :=
  raw_metered v pn pl pr pd error small G (fill := fill) (pad := pad) ⟨rfl,rfl,rfl⟩ rfl .test

theorem flex_secure (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexSecurity pu l r d e enc fill pad S len) :
    UniformSmall (fun z k ↦ ENNReal.ofReal
      |flexRate K e S l r d enc decode z k true - curve (r z) (d z) k|) ∧
      Derived.Reliable M Q H hh K e S B enc decode ∧
      UniformSmall (Growth.flexExcess M Q H hh K e S B enc decode) :=
  flex_metered v pn pl pr pd error small G (fill := fill) (pad := pad) ⟨rfl,rfl,rfl⟩ rfl .test parse

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
