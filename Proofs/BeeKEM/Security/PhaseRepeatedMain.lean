module

public import Proofs.BeeKEM.Security.PhaseRepeatedRates
public import Proofs.BeeKEM.Security.PhaseAutoMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Series

open MeasureTheory Wide Wide.Select Wide.Select.Common Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {n l r d : Nat → Nat}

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
    (v : Dual.Consistent K S) (pl : PolyBound l) (pr : PolyBound r) (pd : PolyBound d)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

local notation "m" => people l
local notation "Q" => queries l r d
local notation "h" => levels l r d
local notation "hh" => depth l r d
local notation "N" => slots l r d
local notation "J" => parts l r d
local notation "A" => family P n l r d
local notation "B" => tagged P n l r d

include v pl pr pd fixed small

theorem raw_main (G : OriginalGames m Q h (Phase.width (positive n) Q N N) S e)
    (fit : G.Runs (Auto.rawTests J (raw P n l r d) hh e fill pad A false)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |rawRate K e S l r d z k true - curve (r z) (d z) k|) ∧
      Reliable m Q h hh K e S A ∧ UniformSmall (Growth.rawExcess m Q h hh K e S A) := by
  rw [← raw_gap]
  exact Auto.raw_rare J v (pl.add (PolyBound.const 1)) (queries_poly pl pr pd)
    (levels_poly pl pr pd) (slots_poly pl pr pd) (slots_poly pl pr pd) fixed small
    (fun _ ↦ Nat.lt_succ_self _) (raw P n l r d) limit (raw_rare K e S l r d) G fit

theorem flex_main (parse : ∀ z, Function.LeftInverse (decode z) (e z)) (G : DerivedGames m Q h S enc)
    (fit : G.Runs (Auto.flexTests J (flex P n l r d) hh enc fill pad B false)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal
      |flexRate K e S l r d enc decode z k true - curve (r z) (d z) k|) ∧
      Derived.Reliable m Q h hh K e S B enc decode ∧
      UniformSmall (Growth.flexExcess m Q h hh K e S B enc decode) := by
  rw [← flex_gap]
  exact Auto.flex_rare J v (pl.add (PolyBound.const 1)) (queries_poly pl pr pd)
    (levels_poly pl pr pd) (slots_poly pl pr pd) (slots_poly pl pr pd) fixed small
    (fun _ ↦ Nat.lt_succ_self _) (flex P n l r d) parse (fun z _ ↦ limit z)
    (flex_rare K e S l r d enc decode) G fit

end Series
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
