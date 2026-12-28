module

public import Proofs.BeeKEM.Security.CommonPackCostRules
public import Proofs.BeeKEM.Security.CommonPackCostPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Select.Meter (Actor)
open Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Compile (Engine)
open Lottery (Short RawPolicy FlexPolicy)

open Online (Schedule)
open Batch.Path

namespace Bundle

abbrev Class (m q B : Nat → Nat) := ∀ F : Schedule m q B, Bundle F → Prop

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h B : Nat → Nat}
    {F : Schedule m q B}

inductive RawScope (h : Nat → Nat) (Z : Class m q B) (Y : RawPolicy P bits m σ) :
    Permit P bits m q h (Online.width q B) (fun _ ↦ 1) B where
  | use {F : Schedule m q B} (V : Bundle F)
      (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
      (e : ∀ z, (P z).SK ↪ Bits (bits z)) (A : Actor.Original P bits m σ)
      (admit : Z F V) (cheap : V.Cheap) (base : Y.base e fill pad)
      (actor : RawPolicy.Allowed Y q A) :
      RawScope h Z Y F.designs _ V.engine (V.raw hh fill pad e A)

inductive FlexScope (h : Nat → Nat) (Z : Class m q B) (Y : FlexPolicy P bits m q σ)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) :
    Permit P bits m q h (Online.width q B) (fun _ ↦ 1) B where
  | use {F : Schedule m q B} (V : Bundle F)
      (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
      (enc : ∀ z, (P z).DK → Bits (bits z)) (T : DerivedCode P bits m q σ)
      (admit : Z F V) (cheap : V.Cheap) (base : Y.base enc fill pad)
      (actor : FlexPolicy.Allowed Y T) :
      FlexScope h Z Y e F.designs _ V.engine (V.flex hh fill pad e T enc)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

abbrev RawGames (h : Nat → Nat) (Z : Class m q B)
    (Y : RawPolicy P bits m σ) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z)) :=
  Meter.RawGames (RawScope h Z Y) Y S len e

abbrev FlexGames (h : Nat → Nat) (Z : Class m q B)
    (Y : FlexPolicy P bits m q σ) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) :=
  Meter.FlexGames (FlexScope h Z Y e) Y S len enc

variable {Z : Class m q B} (V : Bundle F) (pn : PolyBound bits) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (pb : PolyBound B) (cheap : V.Cheap)

include pn pm pq ph pb cheap

theorem raw_runs {Y : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames h Z Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : Z F V) :
    (rawGames G).Runs (F.rawTests hh fill pad e (originals q A)) := by
  obtain ⟨u,pu,active⟩ := actor.2
  exact Meter.raw_runs (hh := hh) pm pq ph pb.clog_two G base actor
    (RawScope.use V hh fill pad e A admit cheap base actor)
    (V.ready pm pq pb cheap) (V.raw_fast hh fill pad e A pn pm pq ph cheap pu active)

theorem flex_runs {Y : FlexPolicy P bits m q σ} {T : DerivedCode P bits m q σ}
    (G : FlexGames h Z Y S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y T) (admit : Z F V) :
    (flexGames G).Runs (F.flexTests hh fill pad e enc (Actor.tagged T)) := by
  obtain ⟨u,pu,active⟩ := actor.2
  exact Meter.flex_runs (hh := hh) pm pq ph pb.clog_two G base actor
    (FlexScope.use V hh fill pad enc T admit cheap base actor)
    (V.ready pm pq pb cheap) (V.flex_fast hh fill pad e T enc pn pm pq ph cheap pu active)

end Bundle

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
