module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicValid
public import Proofs.BeeKEM.Security.CommonCostRouteEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Codes

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open Meter.Actor (originals tagged)
open Programs (bits)
open Lottery (RawPolicy FlexPolicy)
open Common.Compile (OriginalTests DerivedTests)
open Common.Route.Meter (RawCert FlexCert)
open Varying (height positive poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {n m limit r u : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (n z+1)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (n z+1)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}

local notation "M" => All.count m
local notation "Q" => Broadcast.Family.budget m limit r
local notation "B" => bits n
local notation "σ" => States P n m limit
local notation "V" => Family.engine (m := All.count m) (fun _ ↦ 0) m limit (Broadcast.Family.budget m limit r)

variable (sel : Initial P m limit) (tag : NamedTags P m limit r)
    (watch : Watches limit) (vote : Nat → Bool → Bool)

variable (v : Dual.Consistent K S) (pm : PolyBound m) (pl : PolyBound limit)
    (pr : PolyBound r) (pu : PolyBound u) (fixed : Dual.Fixed S ε) (small : Negligible ε)

include v pm pl pr pu fixed small

theorem raw_main {X : RawPolicy P B M σ} (fit : Speed P m limit sel u)
    (games : OriginalTests S len (RawCert V (rawCode sel (height Q)) X) X.unit e)
    (base : X.base e fill pad) (permit : X.player (plain P n m limit r sel watch vote)) :
    let A := originals Q (plain P n m limit r sel watch vote)
    UniformSmall (advantage M Q (height Q) (positive Q) K e S A) ∧
      Reliable M Q (height Q) (positive Q) K e S A := by
  have pq := Broadcast.Family.polynomial pm pl pr
  exact Common.Route.Meter.raw_secure v (pm.add (PolyBound.const 1)) pq (poly_height pq)
    (PolyBound.const 1) (fun _ ↦ Nat.zero_lt_one) (fun _ ↦ rfl) fixed small
    (fun _ ↦ Nat.lt_succ_self _) (raw_ready sel _ pm pl pr pu fit)
    (raw_valid sel watch vote S _) (raw_match sel K)
    (raw_complete sel watch vote (positive Q) K e S) games base
    (raw_permits _ _ _ _ _ _ _ _ pm pl pr pu fit permit)

theorem flex_main {X : FlexPolicy P B M Q σ} (fit : TagSpeed P m limit r tag u)
    {enc : ∀ z, (P z).DK → Bits (n z+1)} {decode : ∀ z, Bits (n z+1) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : DerivedTests S len (FlexCert V (flexCode tag (height Q)) X) X.unit enc)
    (base : X.base enc fill pad) (permit : X.player (announced P n m limit r tag watch vote)) :
    let A := tagged (announced P n m limit r tag watch vote)
    UniformSmall (Derived.advantage M Q (height Q) (positive Q) K e S A enc decode) ∧
      Derived.Reliable M Q (height Q) (positive Q) K e S A enc decode := by
  have pq := Broadcast.Family.polynomial pm pl pr
  exact Common.Route.Meter.flex_secure v (pm.add (PolyBound.const 1)) pq (poly_height pq)
    (PolyBound.const 1) (fun _ ↦ Nat.zero_lt_one) (fun _ ↦ rfl) fixed small
    (fun _ ↦ Nat.lt_succ_self _) parse (flex_ready tag _ pm pl pr pu fit)
    (flex_valid tag watch vote S _) (flex_match tag K)
    (flex_complete tag watch vote (positive Q) K e S _) games base
    (flex_permits _ _ _ _ _ _ _ _ pm pl pr pu fit permit)

end Codes
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
