module

public import Proofs.BeeKEM.Security.PhaseByKeyMain
public import Proofs.BeeKEM.Security.PhaseByKeyBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)

open Phase.Auto (Cuts Budget)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable (J : Cuts q N)
variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pb : PolyBound B) (pn : PolyBound N)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
include v pm pq ph pb pn fixed small room

variable {d : Nat → Nat} (log : Cover.Logarithmic d)
include log

theorem raw_bits {A : Actors P bits m} (U : Original P bits m q h N B)
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (reads : Reads J (lift U) (fun z _ ↦ A z))
    (cost : Budget J (fun z _ ↦ A z) d)
    (rare : RareScored J (lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
    (G : OriginalGames m q h (width bits q N B) S e)
    (fit : G.Runs (rawTests J U hh e fill pad A false)) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  exact raw_rare J v pm pq ph pb pn fixed small room U limit reads (rare.rare log cost) G fit

theorem flex_bits {A : Derived.Actors P bits m q} (U : Tagged P bits m q h N B)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (reads : Reads J U A)
    (cost : Budget J A d)
    (rare : RareScored J U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)
    (G : DerivedGames m q h S enc)
    (fit : G.Runs (flexTests J U hh e enc fill pad A false)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  exact flex_rare J v pm pq ph pb pn fixed small room U parse limit reads (rare.rare log cost) G fit

end Proofs.BeeKEM.Security.Live.Phase.ByKey
