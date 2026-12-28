module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesSeries

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles.Meter

open Growing Live.Wave Wide Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Cost (Tick)
open IdealSecret

namespace Binary
open MeasureTheory SingleChallenge Batch.Path Wide.Select
open Renew (scheme policies bundle)
open Common.Pack.Meter (Bundle)
open Wide.Select.Lottery (RawPolicy FlexPolicy)
open scoped ENNReal

def selection (P : Nat → Suite) (n m r d : Nat → Nat) :=
  tables (succ m) (budget m r d) (cut (original P n m r d))

variable {P : Nat → Suite} {n m r d : Nat → Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits ((succ n) z)}
    {S : ∀ z, Sources (P z) Unit}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits ((succ n) z)}
    {enc : ∀ z, (P z).DK → Bits ((succ n) z)} {decode : ∀ z, Bits ((succ n) z) → (P z).SK}

variable (v : Dual.Consistent K S) (pn : PolyBound n) (pm : PolyBound m)
    (pr : PolyBound r) (pd : PolyBound d) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    {Z : Bundle.Class (succ m) (budget m r d) (fun _ ↦ 1)} {len : ∀ z, (P z).SK → Nat}

include v pn pm pr pd fixed small

theorem raw {Y : RawPolicy P (succ n) (succ m) (States P (succ n) (succ m))}
    (G : Bundle.RawGames (height m r d) Z Y S len e) (codec : Y.base e fill pad)
    (actor : Y.player (plain (original P n m r d)))
    (admit : Z (scheme (policies (selection P n m r d)) (budget m r d))
      (bundle (selection P n m r d))) :
    UniformSmall (advantage (succ m) (budget m r d) (height m r d) (height_pos m r d) K e S
        (rawPlayer (original P n m r d))) ∧
      Reliable (succ m) (budget m r d) (height m r d) (height_pos m r d) K e S
        (rawPlayer (original P n m r d)) ∧
      UniformSmall (Growth.rawExcess (succ m) (budget m r d) (height m r d) (height_pos m r d) K e S
        (rawPlayer (original P n m r d))) := by
  exact raw_secure v (poly pm) (poly_budget pm pr pd) (poly_height pm pr pd) fixed small
    (fun _ ↦ Nat.lt_succ_self _) (poly pn) (poly_unit pn pm pr pd) raw_fits G codec actor admit

theorem flex {Y : FlexPolicy P (succ n) (succ m) (budget m r d) (States P (succ n) (succ m))}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : Bundle.FlexGames (height m r d) Z Y S len e enc) (codec : Y.base enc fill pad)
    (actor : Y.player (tagged (derived P n m r d)))
    (admit : Z (scheme (policies (selection P n m r d)) (budget m r d))
      (bundle (selection P n m r d))) :
    UniformSmall (Derived.advantage (succ m) (budget m r d) (height m r d) (height_pos m r d) K e S
        (flexPlayer (derived P n m r d)) enc decode) ∧
      Derived.Reliable (succ m) (budget m r d) (height m r d) (height_pos m r d) K e S
        (flexPlayer (derived P n m r d)) enc decode ∧
      UniformSmall (Growth.flexExcess (succ m) (budget m r d) (height m r d) (height_pos m r d) K e S
        (flexPlayer (derived P n m r d)) enc decode) := by
  exact flex_secure v (poly pm) (poly_budget pm pr pd) (poly_height pm pr pd) fixed small
    (fun _ ↦ Nat.lt_succ_self _) (poly pn) (poly_unit pn pm pr pd) parse flex_fits G codec actor admit

end Binary

end LocalCycles.Meter
end Proofs.BeeKEM.Security.Live.Phase
