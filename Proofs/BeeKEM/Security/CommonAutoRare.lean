module

public import Proofs.BeeKEM.Security.CommonAutoFanFamily
public import Proofs.BeeKEM.Security.CommonRouteOneKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

structure OriginalGames.Runs (G : OriginalGames m q h L S e)
    (T : Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z)) : Prop where
  keys : G.fastH (Oracle.OneKey.programs (Direct.left T) (sizes m q h))
  cipher : G.fastE (Oracle.Single.programs (Direct.right T) (sizes m q h))
  root : G.fastO (Direct.terminal T)

structure DerivedGames.Runs {enc : ∀ z, (P z).DK → Bits (bits z)} (G : DerivedGames m q h S enc)
    (T : Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z)) : Prop where
  keys : G.fastH (Oracle.OneKey.programs (Flex.left T) (fun z ↦ sizes m q h z+1))
  cipher : G.fastE (Oracle.Single.programs (Flex.right T) (sizes m q h))

variable [∀ z, Countable (X z)]
variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
include v pm pq ph pl fixed small room

theorem raw_rare {A : Actors P bits m} (U : Basic P X bits m q L)
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (rare : ExceptionsRare (lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
    (G : OriginalGames m q h L S e)
    (fit : G.Runs (rawTests U hh e fill pad A false)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A := by
  let g := fun z ↦ plain (e z)
  let actor : Derived.Actors P bits m q := fun z _ ↦ A z
  have ok := valid_scripts (lift U) hh S actor fill g
  have rem := rare_scripts (lift U) hh K e S (fun _ ↦ Data.unchanged) actor fill g
    v (fun z ↦ plain_matches (e z)) rare
  have bound := Route.raw_one (hh := hh) (fill := fill) (pad := pad) (A := A) v pm pq ph pl
    (fun _ ↦ Nat.zero_lt_one) (fun z ↦ (one_mul (L z)).symm) fixed small limit room ok
    (raw_choice U.designs (scriptsRaw hh e fill U A) K)
    G.independent G.lengths G.nike G.se G.output fit.keys fit.cipher fit.root
  exact ⟨bound.1.mpr (residual_small _ _ _ _ _ _ _ _ rem), bound.2⟩

theorem flex_rare {A : Derived.Actors P bits m q} (U : Tagged P X bits m q L)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (rare : ExceptionsRare U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)
    (G : DerivedGames m q h S enc)
    (fit : G.Runs (flexTests U hh enc fill pad A false)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  let g := fun z ↦ derived (enc z)
  have ok := valid_scripts U hh S A fill g
  have rem := rare_scripts U hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
    A fill g v (fun z ↦ derived_matches (enc z) (parse z)) rare
  have bound := Route.flex_one (hh := hh) (fill := fill) (pad := pad) parse v pm pq ph pl
    (fun _ ↦ Nat.zero_lt_one) (fun z ↦ (one_mul (L z)).symm) fixed small limit room ok
    (flex_choice U.designs (scripts U hh A fill g) K) G.uniformKey
    G.independent G.lengths G.nike G.se fit.keys fit.cipher
  exact ⟨bound.1.mpr (residual_small _ _ _ _ _ _ _ _ rem), bound.2⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
