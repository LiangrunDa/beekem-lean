module

public import Proofs.BeeKEM.Security.CommonAutoRare
public import Proofs.BeeKEM.Security.GrowthScore
public import Proofs.BeeKEM.Security.LivePublicBits
public import Proofs.BeeKEM.Security.CoverFamily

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
variable {d : Nat → Nat} (log : Cover.Logarithmic d)
include log

theorem raw_bits {A : Actors P bits m} (U : Basic P X bits m q L)
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (seen : ∀ z, Public.ReadsBits (A z) (d z))
    (rare : ScoreRare (lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
    (G : OriginalGames m q h L S e)
    (fit : G.Runs (rawTests U hh e fill pad A false)) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  have bound := raw_rare v pm pq ph pl fixed small room U limit
    (of_score _ _ _ _ _ _ _ (Cover.log_iff.mp log)
      (fun z ↦ Filter.Eventually.of_forall fun _ ↦ (seen z).branching) rare) G fit
  exact ⟨bound.1, bound.2, Growth.raw_score bound⟩

theorem flex_bits {A : Derived.Actors P bits m q} (U : Tagged P X bits m q L)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (seen : ∀ z t, Public.ReadsBits (A z t) (d z))
    (rare : ScoreRare U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)
    (G : DerivedGames m q h S enc)
    (fit : G.Runs (flexTests U hh enc fill pad A false)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  have bound := flex_rare v pm pq ph pl fixed small room U parse limit
    (of_score _ _ _ _ _ _ _ (Cover.log_iff.mp log)
      (fun z ↦ Filter.Eventually.of_forall fun x ↦ (seen z (Derived.tags x)).branching) rare) G fit
  exact ⟨bound.1, bound.2, Growth.flex_score bound⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
