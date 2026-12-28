module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsCovered
public import Proofs.BeeKEM.Security.PhaseRepeatedRates
public import Proofs.BeeKEM.Security.CommonPackOnlineMain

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

open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (positive n z)}
    {S : ∀ z, Sources (P z) Unit}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (positive n z)}
    {enc : ∀ z, (P z).DK → Bits (positive n z)} {decode : ∀ z, Bits (positive n z) → (P z).SK}

variable (v : Dual.Consistent K S) (error : Dual.Fixed S ε) (small : Negligible ε)

include v error small

section General

variable {hh : ∀ z, 0 < h z} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)

include pm pq ph room

theorem raw_family {A : Actors P (positive n) m}
    (bound : ∀ z, Game.QueryBound (A z) (q z+1))
    (shape : ∀ z, Realized (l z) (A z))
    (G : OriginalGames m q h (fun _ ↦ 1) S e)
    (fit : G.Runs ((protocol m q l).rawTests hh fill pad e A)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) :=
  Online.raw_main (protocol m q l) v pm pq ph (PolyBound.const 1) error small room
    bound (reads _) (sufficient _ _ _ _ _ _ (fun z _ ↦ shape z)) G fit

theorem flex_family {A : Derived.Actors P (positive n) m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (bound : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (shape : ∀ z t, Realized (l z) (A z t))
    (G : DerivedGames m q h S enc)
    (fit : G.Runs ((protocol m q l).flexTests hh fill pad e enc A)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) :=
  Online.flex_main (protocol m q l) v pm pq ph (PolyBound.const 1) error small room
    parse bound (reads _) (sufficient _ _ _ _ _ _ shape) G fit

end General

open Cycles.Series (people queries levels depth queries_poly levels_poly family tagged
  rawRate flexRate raw_gap flex_gap)

local notation "M" => people l
local notation "Q" => queries l r d
local notation "H" => levels l r d
local notation "hh" => depth l r d
local notation "F" => fixed l r d
local notation "A" => family P n l r d
local notation "B" => tagged P n l r d

variable (pl : PolyBound l) (pr : PolyBound r) (pd : PolyBound d)
include pl pr pd

theorem raw_main (G : OriginalGames M Q H (fun _ ↦ 1) S e)
    (fit : G.Runs ((F).rawTests hh fill pad e A)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |rawRate K e S l r d z k true - curve (r z) (d z) k|) ∧
      Reliable M Q H hh K e S A ∧ UniformSmall (Growth.rawExcess M Q H hh K e S A) := by
  rw [← raw_gap]
  exact raw_family v error small (pl.add (PolyBound.const 1)) (queries_poly pl pr pd)
    (levels_poly pl pr pd) (fun _ ↦ Nat.lt_succ_self _) Series.limit (fun _ ↦ All.shape _ _) G fit

theorem flex_main (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : DerivedGames M Q H S enc) (fit : G.Runs ((F).flexTests hh fill pad e enc B)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal
      |flexRate K e S l r d enc decode z k true - curve (r z) (d z) k|) ∧
      Derived.Reliable M Q H hh K e S B enc decode ∧
      UniformSmall (Growth.flexExcess M Q H hh K e S B enc decode) := by
  rw [← flex_gap]
  exact flex_family v error small (pl.add (PolyBound.const 1)) (queries_poly pl pr pd)
    (levels_poly pl pr pd) (fun _ ↦ Nat.lt_succ_self _) parse (fun z _ ↦ Series.limit z)
    (fun _ _ ↦ All.shape _ _) G fit

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
