module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsMain
public import Proofs.BeeKEM.Security.PhaseRepeatedRowsBundle
public import Proofs.BeeKEM.Security.CommonPackCostSchedule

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (positive n z)}
    {S : ∀ z, Sources (P z) Unit}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (positive n z)}
    {enc : ∀ z, (P z).DK → Bits (positive n z)} {decode : ∀ z, Bits (positive n z) → (P z).SK}

open Cycles.Series (people queries levels depth queries_poly levels_poly family tagged
  rawRate flexRate raw_gap flex_gap)

local notation "M" => people l
local notation "Q" => queries l r d
local notation "H" => levels l r d
local notation "heightProof" => depth l r d
local notation "F" => fixed l r d
local notation "A" => family P n l r d
local notation "B" => tagged P n l r d

open Common.Pack.Meter (Bundle rawGames flexGames)
open Wide.Select.Lottery (RawPolicy FlexPolicy)
open Cycles.Meter (Memory work_poly)

variable {len : ∀ z, (P z).SK → Nat}
    (v : Dual.Consistent K S) (pn : PolyBound n) (pl : PolyBound l)
    (pr : PolyBound r) (pd : PolyBound d) (error : Dual.Fixed S ε) (small : Negligible ε)

variable {Z : Bundle.Class (people l) (queries l r d) (fun _ ↦ 1)}

include pn pl pr pd

section Raw

variable {Y : RawPolicy P (positive n) (people l) (fun z ↦ Memory (l z))}
    (G : Bundle.RawGames (levels l r d) Z Y S len e) (base : Y.base e fill pad)
    (source : Y.player (Series.Meter.plain P n l r d)) (allow : Z (fixed l r d) (code l r d))

include G base source allow

theorem raw_runs : (rawGames G).Runs ((F).rawTests heightProof fill pad e A) := by
  have acting : RawPolicy.Allowed Y Q (Series.Meter.plain P n l r d) :=
    ⟨source,_,work_poly pl,Series.Meter.plain_within P n l r d⟩
  have runs := (code l r d).raw_runs (hh := heightProof) (pn.add (PolyBound.const 1))
    (pl.add (PolyBound.const 1)) (queries_poly pl pr pd) (levels_poly pl pr pd)
    (PolyBound.const 1) (code_cheap pl pr pd) G base acting allow
  rw [Series.Meter.plain_value] at runs
  exact runs

variable     [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include v error small in
theorem raw_metered :
    UniformSmall (fun z k ↦ ENNReal.ofReal |rawRate K e S l r d z k true - curve (r z) (d z) k|) ∧
      Reliable M Q H heightProof K e S A ∧ UniformSmall (Growth.rawExcess M Q H heightProof K e S A) :=
  raw_main v error small pl pr pd (rawGames G) (raw_runs pn pl pr pd G base source allow)

end Raw

section Flex

variable {Y : FlexPolicy P (positive n) (people l) (queries l r d) (fun z ↦ Memory (l z))}
    (G : Bundle.FlexGames (levels l r d) Z Y S len e enc) (base : Y.base enc fill pad)
    (source : Y.player (Series.Meter.derived P n l r d)) (allow : Z (fixed l r d) (code l r d))

include G base source allow

theorem flex_runs : (flexGames G).Runs ((F).flexTests heightProof fill pad e enc B) := by
  have acting : FlexPolicy.Allowed Y (Series.Meter.derived P n l r d) :=
    ⟨source,_,work_poly pl,Series.Meter.derived_within P n l r d⟩
  have runs := (code l r d).flex_runs (hh := heightProof) (pn.add (PolyBound.const 1))
    (pl.add (PolyBound.const 1)) (queries_poly pl pr pd) (levels_poly pl pr pd)
    (PolyBound.const 1) (code_cheap pl pr pd) G base acting allow
  rw [Series.Meter.derived_value] at runs
  exact runs

variable     [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include v error small in
theorem flex_metered (parse : ∀ z, Function.LeftInverse (decode z) (e z)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal
      |flexRate K e S l r d enc decode z k true - curve (r z) (d z) k|) ∧
      Derived.Reliable M Q H heightProof K e S B enc decode ∧
      UniformSmall (Growth.flexExcess M Q H heightProof K e S B enc decode) :=
  flex_main v error small pl pr pd parse (flexGames G) (flex_runs pn pl pr pd G base source allow)

end Flex
end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
