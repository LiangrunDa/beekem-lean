module

public import Proofs.BeeKEM.Security.CommonPackCostSchedule
public import Proofs.BeeKEM.Security.CommonPackOnlineMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Select.Meter (Actor)
open Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Compile (Engine)
open Lottery (Short RawPolicy FlexPolicy)

open MeasureTheory SingleChallenge Batch.Path
open scoped ENNReal
open Online (Schedule)

namespace Bundle

variable {P : Nat → Suite} {σ : Nat → Type} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual

variable {F : Schedule m q B} {Z : Class m q B} (V : Bundle F)
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    {len : ∀ z, (P z).SK → Nat}
    (v : Dual.Consistent K S) (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (cheap : V.Cheap)

include v pn pm pq ph pb fixed small room cheap

section Original

variable {Y : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}

theorem raw_one
    (reads : F.Reads (fun z _ ↦ originals q A z))
    (G : RawGames h Z Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : Z F V) :
    Close (rawTotal m q h hh K e S (originals q A))
      (rawPart q (rules F.designs) hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) :=
  Online.raw_one F v pm pq ph pb fixed small room (Actor.originals_limit q A)
    reads (rawGames G) (V.raw_runs pn pm pq ph pb cheap G base actor admit)

theorem raw_rare
    (reads : F.Reads (fun z _ ↦ originals q A z))
    (ok : F.Rare hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z))
    (G : RawGames h Z Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : Z F V) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  Online.raw_rare F v pm pq ph pb fixed small room (Actor.originals_limit q A)
    reads ok (rawGames G) (V.raw_runs pn pm pq ph pb cheap G base actor admit)

theorem raw_main
    (reads : F.Reads (fun z _ ↦ originals q A z))
    (ok : F.Covered hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z))
    (G : RawGames h Z Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : Z F V) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  Online.raw_main F v pm pq ph pb fixed small room (Actor.originals_limit q A)
    reads ok (rawGames G) (V.raw_runs pn pm pq ph pb cheap G base actor admit)

end Original

section DerivedOutput

variable {Y : FlexPolicy P bits m q σ} {T : DerivedCode P bits m q σ}

theorem flex_one
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (reads : F.Reads (Actor.tagged T))
    (G : FlexGames h Z Y S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y T) (admit : Z F V) :
    Close (flexTotal hh K e S (Actor.tagged T) enc decode)
      (flexPart (rules F.designs) hh K e S (Actor.tagged T) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged T) enc decode :=
  Online.flex_one F v pm pq ph pb fixed small room parse (Actor.tagged_limit T)
    reads (flexGames G) (V.flex_runs pn pm pq ph pb cheap G base actor admit)

theorem flex_rare
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (reads : F.Reads (Actor.tagged T))
    (ok : F.Rare hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged T))
    (G : FlexGames h Z Y S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y T) (admit : Z F V) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged T) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged T) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged T) enc decode) :=
  Online.flex_rare F v pm pq ph pb fixed small room parse (Actor.tagged_limit T)
    reads ok (flexGames G) (V.flex_runs pn pm pq ph pb cheap G base actor admit)

theorem flex_main
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (reads : F.Reads (Actor.tagged T))
    (ok : F.Covered hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged T))
    (G : FlexGames h Z Y S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y T) (admit : Z F V) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged T) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged T) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged T) enc decode) :=
  Online.flex_main F v pm pq ph pb fixed small room parse (Actor.tagged_limit T)
    reads ok (flexGames G) (V.flex_runs pn pm pq ph pb cheap G base actor admit)

end DerivedOutput

end Bundle

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
