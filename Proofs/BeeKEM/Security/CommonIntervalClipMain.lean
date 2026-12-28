module

public import Proofs.BeeKEM.Security.CommonIntervalClipClass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {S : ∀ z, Sources (P z) Unit}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (valid : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
include valid pm pq ph fixed small room

theorem raw_secure {A : Actors P bits m} (founder : ∀ z, User (m z))
    (run : ∀ z, Counted (founder z) (q z) (A z))
    (G : Auto.OriginalGames m q h (fun z ↦ q z+2) S e)
    (fit : G.Runs (Auto.rawTests (program P bits q (fun z _ ↦ founder z)) hh e fill pad A false)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A :=
  Auto.raw_rare valid pm pq ph (pq.add (PolyBound.const 2)) fixed small room
    (program P bits q (fun z _ ↦ founder z)) (fun z ↦ (run z).limit)
    (rare (A := fun z _ ↦ A z) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ founder z) (fun z _ ↦ run z)) G fit

theorem flex_secure {A : Derived.Actors P bits m q}
    (founder : ∀ z, Tags (P z) (q z) → User (m z))
    (run : ∀ z tag, Counted (founder z tag) (q z) (A z tag))
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : Auto.DerivedGames m q h S enc)
    (fit : G.Runs (Auto.flexTests (program P bits q founder) hh enc fill pad A false)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode :=
  Auto.flex_rare valid pm pq ph (pq.add (PolyBound.const 2)) fixed small room
    (program P bits q founder) parse (fun z tag ↦ (run z tag).limit)
    (rare hh K e S _ founder run) G fit

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span
