module

public import Proofs.BeeKEM.Security.CommonAutoMain
public import Proofs.BeeKEM.Security.CommonIntervalClipFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Compact

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits m q h w a : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    [∀ z, Countable (X z)]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {S : ∀ z, Sources (P z) Unit}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (valid : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pa : PolyBound a)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
include valid pm pq ph pa fixed small room

theorem raw_secure {A : Actors P bits m} (U : Basic P X bits m q w) (R : Seeds U a)
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (duty : Rare (lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) a)
    (G : OriginalGames m q h (width q a) S e)
    (fit : G.Accepts (rawTests (reduce U R) hh e fill pad A)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A :=
  raw_main valid pm pq ph (width_poly pq pa) fixed small room (reduce U R)
    limit (low (U := lift U) R duty) G fit

theorem flex_secure {A : Derived.Actors P bits m q} (U : Tagged P X bits m q w) (R : Seeds U a)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (duty : Rare U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A a)
    (G : DerivedGames m q h S enc)
    (fit : G.Accepts (flexTests (reduce U R) hh enc fill pad A)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode :=
  flex_main valid pm pq ph (width_poly pq pa) fixed small room (reduce U R)
    parse limit (low R duty) G fit

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Compact
