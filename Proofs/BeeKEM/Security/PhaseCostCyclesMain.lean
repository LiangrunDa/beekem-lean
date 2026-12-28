module

public import Proofs.BeeKEM.Security.PhaseCostCyclesSeries
public import Proofs.BeeKEM.Security.PhaseRepeatedMain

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (positive n z)}
    {S : ∀ z, Sources (P z) Unit}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (positive n z)}
    {enc : ∀ z, (P z).DK → Bits (positive n z)} {decode : ∀ z, Bits (positive n z) → (P z).SK}
    {len : ∀ z, (P z).SK → Nat} {both : Bool}
    (v : Dual.Consistent K S) (pn : PolyBound n) (pl : PolyBound l) (pr : PolyBound r) (pd : PolyBound d)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

local notation "m" => people l
local notation "Q" => queries l r d
local notation "h" => levels l r d
local notation "heightPos" => depth l r d
local notation "N" => slots l r d
local notation "J" => parts l r d
local notation "A" => family P n l r d
local notation "B" => tagged P n l r d

include pn pl pr pd

section Original

variable {W : Auto.Meter.RawPermit P (positive n) (people l) (queries l r d) (slots l r d) (slots l r d)}
    {Y : RawPolicy P (positive n) (people l) (fun z ↦ Memory (l z))}
    (G : Auto.Meter.RawGames (levels l r d) W Y both S len e)
    (base : Y.base e fill pad) (source : Y.player (plain P n l r d))
    (allow : W _ (parts l r d) (Auto.Meter.next (queries l r d)) (rawKits P n l r d))

include G base source allow

theorem raw_runs : (Auto.Meter.rawGames G).Runs
    (Auto.rawTests J (raw P n l r d) heightPos e fill pad A false) := by
  have actor : RawPolicy.Allowed Y Q (plain P n l r d) :=
    ⟨source,_,Cycles.Meter.work_poly pl,plain_within P n l r d⟩
  have fit := Auto.Meter.raw_runs (hh := heightPos) (pn.add (PolyBound.const 1))
    (pl.add (PolyBound.const 1)) (queries_poly pl pr pd) (levels_poly pl pr pd)
    (slots_poly pl pr pd).clog_two (slots_poly pl pr pd) G base actor allow
    (Auto.Meter.singles_timely Q) (raw_fast P n pl pr pd)
  rw [plain_value,raw_eq] at fit
  exact fit

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include v fixed small in
theorem raw_main :
    UniformSmall (fun z k ↦ ENNReal.ofReal |rawRate K e S l r d z k true - curve (r z) (d z) k|) ∧
      Reliable m Q h heightPos K e S A ∧ UniformSmall (Growth.rawExcess m Q h heightPos K e S A) :=
  Series.raw_main v pl pr pd fixed small (Auto.Meter.rawGames G)
    (raw_runs pn pl pr pd G base source allow)

end Original

section DerivedOutput

variable {W : Auto.Meter.FlexPermit P (positive n) (people l) (queries l r d) (slots l r d) (slots l r d)}
    {Y : FlexPolicy P (positive n) (people l) (queries l r d) (fun z ↦ Memory (l z))}
    (G : Auto.Meter.FlexGames (levels l r d) W Y both S len enc)
    (base : Y.base enc fill pad) (source : Y.player (derived P n l r d))
    (allow : W _ (parts l r d) (Auto.Meter.next (queries l r d)) (flexKits P n l r d))

include G base source allow

theorem flex_runs : (Auto.Meter.flexGames G).Runs
    (Auto.flexTests J (flex P n l r d) heightPos enc fill pad B false) := by
  have actor : FlexPolicy.Allowed Y (derived P n l r d) :=
    ⟨source,_,Cycles.Meter.work_poly pl,derived_within P n l r d⟩
  have fit := Auto.Meter.flex_runs (hh := heightPos) (pn.add (PolyBound.const 1))
    (pl.add (PolyBound.const 1)) (queries_poly pl pr pd) (levels_poly pl pr pd)
    (slots_poly pl pr pd).clog_two (slots_poly pl pr pd) G base actor allow
    (Auto.Meter.singles_timely Q) (flex_fast P n pl pr pd)
  rw [derived_value,flex_eq] at fit
  exact fit

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include v fixed small in
theorem flex_main (parse : ∀ z, Function.LeftInverse (decode z) (e z)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal
      |flexRate K e S l r d enc decode z k true - curve (r z) (d z) k|) ∧
      Derived.Reliable m Q h heightPos K e S B enc decode ∧
      UniformSmall (Growth.flexExcess m Q h heightPos K e S B enc decode) :=
  Series.flex_main v pl pr pd fixed small parse (Auto.Meter.flexGames G)
    (flex_runs pn pl pr pd G base source allow)

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Phase.Cycles.Series.Meter
