module

public import Proofs.BeeKEM.Security.CommonAutoGames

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

variable [∀ z, Countable (X z)]
variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
include v pm pq ph pl fixed small room

theorem raw_main {A : Actors P bits m} (U : Basic P X bits m q L)
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (low : Low (lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
    (G : OriginalGames m q h L S e)
    (fit : G.Accepts (rawTests U hh e fill pad A)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A := by
  let key := fun z ↦ plain (e z)
  let actor : Derived.Actors P bits m q := fun z _ ↦ A z
  have ok := approved (lift U) hh S actor fill key
  have rare := small_risk (lift U) hh K e S (fun _ ↦ Data.unchanged) actor fill key
    v (fun z ↦ plain_matches (e z)) low
  exact Census.raw_one (hh := hh) (fill := fill) (pad := pad) (A := A) v pm pq ph pl
    (fun _ ↦ Nat.zero_lt_one) (fun z ↦ (one_mul (L z)).symm) fixed small limit room ok
    (raw_choice U.designs (scriptsRaw hh e fill U A) K) rare
    G.independent G.lengths G.nike G.se G.output
    (fit.keys false) (fit.cipher false) (fit.root false)
    (fit.keys true) (fit.cipher true) (fit.root true)

theorem flex_main {A : Derived.Actors P bits m q} (U : Tagged P X bits m q L)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (low : Low U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)
    (G : DerivedGames m q h S enc)
    (fit : G.Accepts (flexTests U hh enc fill pad A)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  let key := fun z ↦ derived (enc z)
  have ok := approved U hh S A fill key
  have rare := small_risk U hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
    A fill key v (fun z ↦ derived_matches (enc z) (parse z)) low
  exact Census.flex_one (hh := hh) (fill := fill) (pad := pad) parse v pm pq ph pl
    (fun _ ↦ Nat.zero_lt_one) (fun z ↦ (one_mul (L z)).symm) fixed small limit room ok
    (flex_choice U.designs (scripts U hh A fill key) K) G.uniformKey rare
    G.independent G.lengths G.nike G.se
    (fit.keys false) (fit.cipher false) (fit.keys true) (fit.cipher true)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
