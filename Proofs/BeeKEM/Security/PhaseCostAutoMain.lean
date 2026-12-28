module

public import Proofs.BeeKEM.Security.PhaseCostAutoPermit
public import Proofs.BeeKEM.Security.PhaseAutoMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto.Meter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Lottery (RawPolicy FlexPolicy)

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable [∀ z, Countable (X z)]
variable {σ : Nat → Type} {len : ∀ z, (P z).SK → Nat} {J : Cuts q N} {R : Schedules J}
    {both : Bool}
variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L) (pn : PolyBound N)
    (pb : PolyBound bits) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
include v pm pq ph pl pn pb fixed small room

section Original

variable {W : RawPermit P bits m q N L} {Y : RawPolicy P bits m σ}
    {A : Actor.Original P bits m σ} {U : PlainKit P X bits m q N L}

theorem raw_rare (G : RawGames h W Y both S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W X J R U) (load : Timely R) (fast : Fast U)
    (rare : RareError J (lift (scheme U)) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  Phase.Auto.raw_rare J v pm pq ph pl pn fixed small room (scheme U)
    (fun z ↦ (A z).queryBound (q z+1)) rare (rawGames G)
    (raw_runs pb pm pq ph pn.clog_two pl G base actor admit load fast)

theorem raw_main (G : RawGames h W Y true S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W X J R U) (load : Timely R) (fast : Fast U)
    (low : Low J (lift (scheme U)) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  Phase.Auto.raw_main J v pm pq ph pl pn fixed small room (scheme U)
    (fun z ↦ (A z).queryBound (q z+1)) low (rawGames G)
    (raw_accepts pb pm pq ph pn.clog_two pl G base actor admit load fast)

end Original

section DerivedOutput

variable {W : FlexPermit P bits m q N L} {Y : FlexPolicy P bits m q σ}
    {B : DerivedCode P bits m q σ} {V : TaggedKit P X bits m q N L}

theorem flex_rare (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames h W Y both S len enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y B) (admit : W X J R V) (load : Timely R) (fast : Fast V)
    (rare : RareError J (scheme V) hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged B)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged B) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged B) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged B) enc decode) :=
  Phase.Auto.flex_rare J v pm pq ph pl pn fixed small room (scheme V) parse
    (fun z t ↦ (B z t).value.queryBound (q z+1)) rare (flexGames G)
    (flex_runs pb pm pq ph pn.clog_two pl G base actor admit load fast)

theorem flex_main (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames h W Y true S len enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y B) (admit : W X J R V) (load : Timely R) (fast : Fast V)
    (low : Low J (scheme V) hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged B)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged B) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged B) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged B) enc decode) :=
  Phase.Auto.flex_main J v pm pq ph pl pn fixed small room (scheme V) parse
    (fun z t ↦ (B z t).value.queryBound (q z+1)) low (flexGames G)
    (flex_accepts pb pm pq ph pn.clog_two pl G base actor admit load fast)

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Phase.Auto.Meter
