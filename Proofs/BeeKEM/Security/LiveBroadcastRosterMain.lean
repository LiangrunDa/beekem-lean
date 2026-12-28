module

public import Proofs.BeeKEM.Security.LiveBroadcastRosterValid

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Codes

open Dynamic.Picker (Selector Memory)
open Programs (bits)
open Meter.Actor (originals tagged RawPrice FlexPrice)
open Common.Route (Initial Tags)
open Lottery (RawPolicy FlexPolicy)
open Proofs.BeeKEM.Security.Batch.Path
open Common.Compile (OriginalTests DerivedTests)
open Common.Route.Meter (RawCert FlexCert)
open Varying (height positive poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {n m limit q u : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (n z+1)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (n z+1)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}

local notation "B" => bits n
local notation "σ" => States P n m limit

variable (plan : Tables m limit) (sel : Selectors P m limit)
    (tag : Headers P m limit q) (a : ∀ z, User (m z)) (vote : Nat → Bool → Bool)
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (pu : PolyBound u)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (fit : Fits q plan)

include v pm pq pu fixed small fit

theorem raw_main {X : RawPolicy P B m σ}
    (same : Regular plan sel a) (speed : Speed sel u)
    (games : OriginalTests S len (RawCert (check m q) (rawCode q (height q) plan sel a) X) X.unit e)
    (base : X.base e fill pad) (permit : X.player (plain n plan sel vote)) :
    let A := originals q (plain n plan sel vote)
    UniformSmall (advantage m q (height q) (positive q) K e S A) ∧
      Reliable m q (height q) (positive q) K e S A :=
  Common.Route.Meter.raw_secure v pm pq (poly_height pq) (PolyBound.const 1)
    (fun _ ↦ Nat.zero_lt_one) (fun _ ↦ rfl) fixed small (fun _ ↦ Nat.lt_succ_self _)
    (raw_ready q _ plan sel a pm pq pu speed)
    (raw_valid q _ plan sel vote S) (raw_match q _ plan sel K a same)
    (raw_complete q _ plan sel vote K S (positive q) e fit) games base
    (raw_permission _ _ _ _ _ fit pq pu speed permit)

theorem flex_main {X : FlexPolicy P B m q σ}
    (same : Consistent q plan tag) (speed : Time q tag u)
    {enc : ∀ z, (P z).DK → Bits (n z+1)} {decode : ∀ z, Bits (n z+1) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : DerivedTests S len (FlexCert (check m q) (flexCode q (height q) plan tag) X) X.unit enc)
    (base : X.base enc fill pad) (permit : X.player (announced q n plan tag vote)) :
    let A := tagged (announced q n plan tag vote)
    UniformSmall (Derived.advantage m q (height q) (positive q) K e S A enc decode) ∧
      Derived.Reliable m q (height q) (positive q) K e S A enc decode :=
  Common.Route.Meter.flex_secure v pm pq (poly_height pq) (PolyBound.const 1)
    (fun _ ↦ Nat.zero_lt_one) (fun _ ↦ rfl) fixed small (fun _ ↦ Nat.lt_succ_self _) parse
    (flex_ready q _ plan tag pm pq pu speed)
    (flex_valid q _ plan tag vote S) (flex_match q _ plan tag K same)
    (flex_complete q _ plan tag vote K S (positive q) e _ fit) games base
    (flex_permission _ _ _ _ _ fit pq pu speed permit)

end Codes
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster
