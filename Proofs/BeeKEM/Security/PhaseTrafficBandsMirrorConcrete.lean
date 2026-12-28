module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorThree
public import Proofs.BeeKEM.Security.VaryProtocol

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

namespace Three

open MeasureTheory Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}

open IdealSecret SingleChallenge
open Common.Pack.Meter (Bundle Routines Timed)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Wide.Select.Lottery (RawPolicy FlexPolicy)

abbrev users (_ : Nat) := 2

abbrev capacity (early late : Nat → Nat) := fun z ↦ cap (early z) (late z)

theorem poly {early late : Nat → Nat} (pe : PolyBound early) (pl : PolyBound late) :
    PolyBound (capacity early late) :=
  ((PolyBound.const 14).add ((PolyBound.const 2).mul pe)).add ((PolyBound.const 2).mul pl)

variable {fee early late : Nat → Nat} (watch : Nat → Watch) (axis : ∀ z, Fin (bits z))

def plain (early late : Nat → Nat) (gate : ∀ z, (P z).PK → Tick Bool) :
    Direct P bits users :=
  fun z ↦ plan (early z) (late z) (watch z) (one (gate z) (axis z) true)

def given (early late : Nat → Nat)
    (gate : ∀ z, (Wide.Slot (capacity early late z) → (P z).PK) → (P z).PK → Tick Bool) :
    Announced P bits users (capacity early late) :=
  fun z tags ↦ ⟨plan (early z) (late z) (watch z) (one (gate z tags) (axis z) true),1⟩

theorem plain_fast (gate : ∀ z, (P z).PK → Tick Bool)
    (cost : ∀ z v, (gate z v).steps ≤ fee z) :
    Fast (plain (P := P) watch axis early late gate) (capacity early late) 2 (fun z ↦ fee z+5) :=
  fun z ↦ fits (one_fast _ _ _ (cost z))

theorem given_fast
    (gate : ∀ z, (Wide.Slot (capacity early late z) → (P z).PK) → (P z).PK → Tick Bool)
    (cost : ∀ z t v, (gate z t v).steps ≤ fee z) :
    FastTags (given (P := P) watch axis early late gate) 2 (fun z ↦ fee z+5) :=
  fun z tags ↦ ⟨show 1 ≤ fee z+5 by omega,fits (one_fast _ _ _ (cost z tags))⟩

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

variable {unit : Nat → Nat} {len : ∀ z, (P z).SK → Nat}
    (v : Dual.Consistent K S) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (pe : PolyBound early) (pl : PolyBound late) (pf : PolyBound fee)
    (pu : PolyBound unit) (pn : PolyBound bits)
include v fixed small pe pl pf pu pn

local notation "bound" => capacity early late
local notation "dep" => Varying.height bound
local notation "posH" => Varying.positive bound

theorem raw (gate : ∀ z, (P z).PK → Tick Bool)
    (cost : ∀ z key, (gate z key).steps ≤ fee z)
    (G : Bundle.RawGames dep (Permitted users bound 2)
      (original pu (plain (P := P) watch axis early late gate) e fill pad) S len e) :
    let A := originals bound (rawCode (plain (P := P) watch axis early late gate))
    UniformSmall (advantage users bound dep posH K e S A) ∧
      Reliable users bound dep posH K e S A ∧
      UniformSmall (Growth.rawExcess users bound dep posH K e S A) :=
  raw_result (fill := fill) (pad := pad) v (PolyBound.const 2) (poly pe pl)
    (Varying.poly_height (poly pe pl)) fixed small (fun _ ↦ Nat.lt_succ_self _)
    (pf.add (PolyBound.const 5)) pu pn _ (plain_fast (P := P) watch axis gate cost) G

theorem flex
    (gate : ∀ z, (Wide.Slot (bound z) → (P z).PK) → (P z).PK → Tick Bool)
    (cost : ∀ z t key, (gate z t key).steps ≤ fee z)
    (parse : ∀ z, Function.LeftInverse (interpret z) (e z))
    (G : Bundle.FlexGames dep (Permitted users bound 2)
      (exported pu (given (P := P) watch axis early late gate) enc fill pad) S len e enc) :
    let A := Actor.tagged (flexCode (given (P := P) watch axis early late gate))
    UniformSmall (Derived.advantage users bound dep posH K e S A enc interpret) ∧
      Derived.Reliable users bound dep posH K e S A enc interpret ∧
      UniformSmall (Growth.flexExcess users bound dep posH K e S A enc interpret) :=
  flex_result (fill := fill) (pad := pad) v (PolyBound.const 2) (poly pe pl)
    (Varying.poly_height (poly pe pl)) fixed small (fun _ ↦ Nat.lt_succ_self _)
    (pf.add (PolyBound.const 5)) pu pn _ (given_fast (P := P) watch axis gate cost) parse G

end Three

end Meter

end Example

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
