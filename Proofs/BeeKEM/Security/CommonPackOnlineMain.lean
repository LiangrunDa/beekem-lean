module

public import Proofs.BeeKEM.Security.CommonPackCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Residual

variable (F : Schedule m q B)
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pb : PolyBound B) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)

include v pm pq ph pb fixed small room

theorem raw_one {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (reads : F.Reads (fun z _ ↦ A z))
    (G : OriginalGames m q h B S e) (fit : G.Runs (F.rawTests hh fill pad e A)) :
    Close (rawTotal m q h hh K e S A) (rawPart q (rules F.designs) hh K e S A) ∧
      Reliable m q h hh K e S A :=
  Pack.raw_one (J := F.designs)
    (R := F.locators hh (fun z ↦ plain (e z)) fill pad e (fun z _ ↦ A z))
    v pm pq ph pb (fun _ ↦ Nat.zero_lt_one) (fun _ ↦ (one_mul _).symm)
    fixed small room limit
    (fun z k hk ↦ ⟨_,F.sound z k,reads z k hk (fun _ ↦
      (Classical.choice (nonempty_of_isProbabilityMeasure (S z).pairs)).1)⟩)
    (fun z k _ ↦ F.conforms hh _ fill pad e _ z k) G fit

theorem flex_one {A : Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (reads : F.Reads A)
    (G : DerivedGames m q h S enc) (fit : G.Runs (F.flexTests hh fill pad e enc A)) :
    Close (flexTotal hh K e S A enc decode) (flexPart (rules F.designs) hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode :=
  Pack.flex_one (J := F.designs) (R := F.locators hh (fun z ↦ derived (enc z)) fill pad e A)
    v pm pq ph pb (fun _ ↦ Nat.zero_lt_one) (fun _ ↦ (one_mul _).symm)
    fixed small room parse limit (fun z k hk ↦ ⟨_,F.sound z k,reads z k hk⟩)
    (fun z k _ ↦ F.conforms hh _ fill pad e _ z k) G fit

theorem raw_rare {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (reads : F.Reads (fun z _ ↦ A z))
    (ok : F.Rare hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
    (G : OriginalGames m q h B S e) (fit : G.Runs (F.rawTests hh fill pad e A)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  have sol := raw_one F v pm pq ph pb fixed small room limit reads G fit
  have ki := sol.1.transfer (F.gap_small hh K e S _ _ ok)
  exact ⟨ki,sol.2,Growth.raw_score ⟨ki,sol.2⟩⟩

theorem raw_main {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (reads : F.Reads (fun z _ ↦ A z))
    (ok : F.Covered hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
    (G : OriginalGames m q h B S e) (fit : G.Runs (F.rawTests hh fill pad e A)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) :=
  raw_rare F v pm pq ph pb fixed small room limit reads (F.rare _ _ _ _ _ _ ok) G fit

theorem flex_rare {A : Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (reads : F.Reads A)
    (ok : F.Rare hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)
    (G : DerivedGames m q h S enc) (fit : G.Runs (F.flexTests hh fill pad e enc A)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  have sol := flex_one F v pm pq ph pb fixed small room parse limit reads G fit
  have ki := sol.1.transfer (F.gap_small hh K e S _ _ ok)
  exact ⟨ki,sol.2,Growth.flex_score ⟨ki,sol.2⟩⟩

theorem flex_main {A : Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (reads : F.Reads A)
    (ok : F.Covered hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)
    (G : DerivedGames m q h S enc) (fit : G.Runs (F.flexTests hh fill pad e enc A)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) :=
  flex_rare F v pm pq ph pb fixed small room parse limit reads (F.rare _ _ _ _ _ _ ok) G fit

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Online
