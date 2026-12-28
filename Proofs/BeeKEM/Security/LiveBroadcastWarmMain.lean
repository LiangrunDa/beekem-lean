module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmValid

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Family

open Programs (bits)
open Roster.Codes (series Windows)
open Meter.Actor (originals tagged RawPrice FlexPrice)
open Lottery (RawPolicy FlexPolicy)
open Proofs.BeeKEM.Security.Batch.Path
open Common.Compile (OriginalTests DerivedTests)
open Common.Route.Meter (RawCert FlexCert)
open Varying (height positive poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {n m q u : Nat → Nat}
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
local notation "σ" => States P m n
local notation "V" => Roster.Codes.check m q
local notation "J" => series m q

variable (plain : Raw P m) (charged : Tagged P m q)
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (pu : PolyBound u)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

include v pm pq pu fixed small

theorem raw_main {X : RawPolicy P B m σ}
    (ok : Fits plain q u)
    (games : OriginalTests S len (RawCert V (rawCode (positive q) plain q) X) X.unit e)
    (base : X.base e fill pad) (permit : X.player (plainCode plain n)) :
    let A := originals q (plainCode plain n)
    UniformSmall (advantage m q (height q) (positive q) K e S A) ∧
      Reliable m q (height q) (positive q) K e S A :=
  Common.Route.Meter.raw_secure v pm pq (poly_height pq) (PolyBound.const 1)
    (fun _ ↦ Nat.zero_lt_one) (fun _ ↦ rfl) fixed small (fun _ ↦ Nat.lt_succ_self _)
    (raw_ready (positive q) plain pm pq (poly_height pq) pu ok)
    (raw_valid _ _ ok) (raw_match _ _ ok K)
    (raw_complete _ _ v e ok) games base
    (raw_permits _ pq pu ok permit)

theorem flex_main {X : FlexPolicy P B m q σ}
    (ok : FitsTags charged u)
    {enc : ∀ z, (P z).DK → Bits (n z+1)} {decode : ∀ z, Bits (n z+1) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : DerivedTests S len (FlexCert V (flexCode (positive q) charged) X) X.unit enc)
    (base : X.base enc fill pad) (permit : X.player (taggedCode charged n)) :
    let A := tagged (taggedCode charged n)
    UniformSmall (Derived.advantage m q (height q) (positive q) K e S A enc decode) ∧
      Derived.Reliable m q (height q) (positive q) K e S A enc decode :=
  Common.Route.Meter.flex_secure v pm pq (poly_height pq) (PolyBound.const 1)
    (fun _ ↦ Nat.zero_lt_one) (fun _ ↦ rfl) fixed small (fun _ ↦ Nat.lt_succ_self _) parse
    (flex_ready (positive q) charged pm pq (poly_height pq) pu ok)
    (flex_valid _ _ ok) (flex_match _ _ ok K)
    (flex_complete _ _ v e ok _) games base
    (flex_permits _ pq pu ok permit)

end Family
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
