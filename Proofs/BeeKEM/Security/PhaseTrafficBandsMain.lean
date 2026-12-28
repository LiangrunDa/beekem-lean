module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsSchedule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

open MeasureTheory Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {r : Nat}

open IdealSecret SingleChallenge
open Common.Pack.Meter (Bundle Routines Timed)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Wide.Select.Lottery (RawPolicy FlexPolicy)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {interpret : ∀ z, Bits (bits z) → (P z).SK}

variable {hh : ∀ z, 0 < h z} (v : Dual.Consistent K S) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)

open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)

include v pm pq ph fixed small room

theorem raw_main {A : Actors P bits m} (r : Nat)
    (queries : ∀ z, Game.QueryBound (A z) (q z+1))
    (ok : Scoped (q := q) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) r)
    (G : OriginalGames m q h (counts m q r) S e)
    (fit : G.Runs ((schedule m q r).rawTests hh fill pad e A)) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧ UniformSmall (Growth.rawExcess m q h hh K e S A) :=
  Online.raw_main (schedule m q r) v pm pq ph (width_poly pm pq r) fixed small room
    queries (reads _ _) (sufficient _ _ _ _ _ _ ok) G fit

theorem flex_main {A : Derived.Actors P bits m q} (r : Nat)
    (parse : ∀ z, Function.LeftInverse (interpret z) (e z))
    (queries : ∀ z tags, Game.QueryBound (A z tags) (q z+1))
    (ok : Scoped hh K e S (fun z ↦ Derived.transform (enc z) (interpret z)) A r)
    (G : DerivedGames m q h S enc)
    (fit : G.Runs ((schedule m q r).flexTests hh fill pad e enc A)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc interpret) ∧
      Derived.Reliable m q h hh K e S A enc interpret ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc interpret) :=
  Online.flex_main (schedule m q r) v pm pq ph (width_poly pm pq r) fixed small room
    parse queries (reads _ _) (sufficient _ _ _ _ _ _ ok) G fit

variable {σ : Nat → Type} {Z : Bundle.Class m q (counts m q r)}
    {len : ∀ z, (P z).SK → Nat} (pn : PolyBound bits)

include pn

theorem raw_metered {Y : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (ok : Scoped (q := q) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) r)
    (G : Bundle.RawGames h Z Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : Z (schedule m q r) (bundle m q r)) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  (bundle m q r).raw_main v pn pm pq ph (width_poly pm pq r) fixed small room (cheap pm pq r)
    (reads _ _) (sufficient _ _ _ _ _ _ ok) G base actor admit

theorem flex_metered {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (interpret z) (e z))
    (ok : Scoped hh K e S (fun z ↦ Derived.transform (enc z) (interpret z)) (Actor.tagged A) r)
    (G : Bundle.FlexGames h Z Y S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y A) (admit : Z (schedule m q r) (bundle m q r)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc interpret) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc interpret ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc interpret) :=
  (bundle m q r).flex_main v pn pm pq ph (width_poly pm pq r) fixed small room (cheap pm pq r)
    parse (reads _ _) (sufficient _ _ _ _ _ _ ok) G base actor admit

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
