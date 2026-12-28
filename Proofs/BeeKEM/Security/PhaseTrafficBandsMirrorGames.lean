module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorSeries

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

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

namespace Example

open Live.Growing Live.Growing.RepeatedRecovery
open Broadcast.CommonRound
open IdealSecret
variable {P : Suite} {p n : Nat} {xs : List (User m)} {w : Watch}
    {u : User m} {z : Public.Group (User m) P} {y : Query (User m)}

local notation "team" => a :: b :: xs
local notation "startOp" => Growing.RepeatedRecovery.target p xs.length

namespace Meter

open Live.Wave
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Syntax (BatchCase)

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

variable {u unit : Nat → Nat} (pu : PolyBound u) (pp : PolyBound unit)
    (pn : PolyBound bits) {len : ∀ z, (P z).SK → Nat}

def original (pp : PolyBound unit) (A : Direct P bits m)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) :
    RawPolicy P bits m (States P bits m) where
  unit := unit
  poly := pp
  base e' f p := e' = e ∧ f = fill ∧ p = pad
  player B := B = rawCode A

def exported (pp : PolyBound unit) (B : Announced P bits m q)
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) :
    FlexPolicy P bits m q (States P bits m) where
  unit := unit
  poly := pp
  base enc' f p := enc' = enc ∧ f = fill ∧ p = pad
  player A := A = flexCode B

include v pm pq ph fixed small room pu pp pn

theorem raw_result (A : Direct P bits m) (ok : Fast A q r u)
    (G : Bundle.RawGames h (Permitted m q r) (original pp A e fill pad) S len e) :
    let players := originals q (rawCode A)
    UniformSmall (advantage m q h hh K e S players) ∧
      Reliable m q h hh K e S players ∧
      UniformSmall (Growth.rawExcess m q h hh K e S players) :=
  raw_metered (A := rawCode A) (fill := fill) (pad := pad) (hh := hh)
    v pm pq ph fixed small room pn (raw_scope A hh K e S _ ok)
    G ⟨rfl,rfl,rfl⟩ (raw_permits A pu ok rfl)

theorem flex_result (B : Announced P bits m q) (ok : FastTags B r u)
    (parse : ∀ z, Function.LeftInverse (interpret z) (e z))
    (G : Bundle.FlexGames h (Permitted m q r) (exported pp B enc fill pad) S len e enc) :
    let players := Actor.tagged (flexCode B)
    UniformSmall (Derived.advantage m q h hh K e S players enc interpret) ∧
      Derived.Reliable m q h hh K e S players enc interpret ∧
      UniformSmall (Growth.flexExcess m q h hh K e S players enc interpret) :=
  flex_metered (A := flexCode B) (fill := fill) (pad := pad) (hh := hh)
    v pm pq ph fixed small room pn parse (flex_scope B hh K e S _ ok)
    G ⟨rfl,rfl,rfl⟩ (flex_permits B pu ok rfl)

end Meter

end Example

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
