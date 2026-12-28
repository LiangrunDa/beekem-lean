module

public import Proofs.BeeKEM.Security.PhaseCostByKeyPermit
public import Proofs.BeeKEM.Security.PhaseByKeyMain
public import Proofs.BeeKEM.Security.PhaseByKeyBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Meter (Actor)
open Phase.Auto (Cuts Budget)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Lottery (RawPolicy FlexPolicy)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {σ : Nat → Type} {len : ∀ z, (P z).SK → Nat} {J : Cuts q N} {R : Schedules J}
    {both : Bool}
variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound B) (pn : PolyBound N)
    (pb : PolyBound bits) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
include v pm pq ph pl pn pb fixed small room

section Original

variable {U : ByKey.Original P bits m q h N B} {V : RawGenerators U}
    {W : RawPermit P bits m q h N B} {Y : RawPolicy P bits m σ}
    {A : Actor.Original P bits m σ}

theorem raw_rare (G : RawGames h W Y both S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W J R U V) (load : Timely R) (fast : RawFast V)
    (reads : Reads J (ByKey.lift U) (fun z _ ↦ originals q A z))
    (rare : RareError J (ByKey.lift U) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  ByKey.raw_rare J v pm pq ph pl pn fixed small room U
    (fun z ↦ (A z).queryBound (q z+1)) reads rare (rawGames G)
    (raw_runs pb pm pq ph pn.clog_two pl G base actor admit load fast)

theorem raw_bits {d : Nat → Nat} (log : Cover.Logarithmic d) (G : RawGames h W Y both S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W J R U V) (load : Timely R) (fast : RawFast V)
    (reads : Reads J (ByKey.lift U) (fun z _ ↦ originals q A z))
    (cost : Budget J (fun z _ ↦ originals q A z) d)
    (rare : RareScored J (ByKey.lift U) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  raw_rare v pm pq ph pl pn pb fixed small room G base actor admit load fast reads
    (rare.rare log cost)

theorem raw_main (G : RawGames h W Y true S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W J R U V) (load : Timely R) (fast : RawFast V)
    (reads : Reads J (ByKey.lift U) (fun z _ ↦ originals q A z))
    (low : Low J (ByKey.lift U) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  ByKey.raw_main J v pm pq ph pl pn fixed small room U
    (fun z ↦ (A z).queryBound (q z+1)) reads low (rawGames G)
    (raw_accepts pb pm pq ph pn.clog_two pl G base actor admit load fast)

end Original

section DerivedOutput

variable {F : ByKey.Tagged P bits m q h N B} {Z : FlexGenerators F}
    {W : FlexPermit P bits m q h N B} {Y : FlexPolicy P bits m q σ}
    {T : DerivedCode P bits m q σ}

theorem flex_rare (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames h W Y both S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y T) (admit : W J R F Z) (load : Timely R) (fast : FlexFast Z)
    (reads : Reads J F (Actor.tagged T))
    (rare : RareError J F hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged T)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged T) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged T) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged T) enc decode) :=
  ByKey.flex_rare J v pm pq ph pl pn fixed small room F parse
    (fun z t ↦ (T z t).value.queryBound (q z+1)) reads rare (flexGames G)
    (flex_runs pb pm pq ph pn.clog_two pl G base actor admit load fast)

theorem flex_bits {d : Nat → Nat} (log : Cover.Logarithmic d) (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames h W Y both S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y T) (admit : W J R F Z) (load : Timely R) (fast : FlexFast Z)
    (reads : Reads J F (Actor.tagged T))
    (cost : Budget J (Actor.tagged T) d)
    (rare : RareScored J F hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged T)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged T) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged T) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged T) enc decode) :=
  flex_rare v pm pq ph pl pn pb fixed small room parse G base actor admit load fast reads
    (rare.rare log cost)

theorem flex_main (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames h W Y true S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y T) (admit : W J R F Z) (load : Timely R) (fast : FlexFast Z)
    (reads : Reads J F (Actor.tagged T))
    (low : Low J F hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged T)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged T) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged T) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged T) enc decode) :=
  ByKey.flex_main J v pm pq ph pl pn fixed small room F parse
    (fun z t ↦ (T z t).value.queryBound (q z+1)) reads low (flexGames G)
    (flex_accepts pb pm pq ph pn.clog_two pl G base actor admit load fast)

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter
