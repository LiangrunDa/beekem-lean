module

public import Proofs.BeeKEM.Security.PhaseRenewFamily
public import Proofs.BeeKEM.Security.CommonPackOnlineMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat}

open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

variable {hh : ∀ z, 0 < h z} (v : Dual.Consistent K S) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)

variable {R : Rules m}

include v pm pq ph fixed small room

theorem raw_main {A : Actors P bits m}
    (bound : ∀ z, Game.QueryBound (A z) (q z+1))
    (ok : Rare (q := q) R hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
    (G : OriginalGames m q h (fun _ ↦ 1) S e)
    (fit : G.Runs ((scheme R q).rawTests hh fill pad e A)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) :=
  Online.raw_rare (scheme R q) v pm pq ph (PolyBound.const 1) fixed small room
    bound (reads _ _) ok.transfer G fit

theorem flex_main {A : Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (bound : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (ok : Rare R hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)
    (G : DerivedGames m q h S enc)
    (fit : G.Runs ((scheme R q).flexTests hh fill pad e enc A)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) :=
  Online.flex_rare (scheme R q) v pm pq ph (PolyBound.const 1) fixed small room
    parse bound (reads _ _) ok.transfer G fit

theorem raw_screened (C : Config m) (A : Actors P bits m)
    (bound : ∀ z, Game.QueryBound (A z) (q z+1))
    (G : OriginalGames m q h (fun _ ↦ 1) S e)
    (fit : G.Runs ((scheme (preset C) q).rawTests hh fill pad e (original C A))) :
    UniformSmall (advantage m q h hh K e S (original C A)) ∧
      Reliable m q h hh K e S (original C A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (original C A)) :=
  raw_main v pm pq ph fixed small room (fun z ↦ screen_bound (bound z))
    (filtered_scored C (fun z _ ↦ A z)).rare G fit

theorem flex_screened (C : Config m) (A : Derived.Actors P bits m q)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (bound : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (G : DerivedGames m q h S enc)
    (fit : G.Runs ((scheme (preset C) q).flexTests hh fill pad e enc (filtered C A))) :
    UniformSmall (Derived.advantage m q h hh K e S (filtered C A) enc decode) ∧
      Derived.Reliable m q h hh K e S (filtered C A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (filtered C A) enc decode) :=
  flex_main v pm pq ph fixed small room parse (fun z t ↦ screen_bound (bound z t))
    (filtered_scored C A).rare G fit

end Renew
end Proofs.BeeKEM.Security.Live.Phase
