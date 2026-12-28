module

public import Proofs.BeeKEM.Security.CommonPackCostFamily
public import Proofs.BeeKEM.Security.CommonPackMain
public import Proofs.BeeKEM.Security.CommonCostTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Select.Meter (Actor)
open Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Compile (Engine)
open Lottery (Short RawPolicy FlexPolicy)

open Compile (OriginalTests DerivedTests)
open Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Batch.Path

abbrev Permit (P : Nat → Suite) (bits m q h L M B : Nat → Nat) :=
  ∀ (J : Series m q L M) (R : Decoders P bits m q h L B), Engine J → Locators R → Prop

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h L M B p r u : Nat → Nat}
    {J : Series m q L M} {R : Decoders P bits m q h L B}

inductive RawCert (W : Permit P bits m q h L M B) (Y : RawPolicy P bits m σ) :
    Compile.Original.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ B z * budget q z) where
  | run {J : Series m q L M} {R : Decoders P bits m q h L B} (C : Locators R) (V : Engine J)
      (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
      (e : ∀ z, (P z).SK ↪ Bits (bits z)) (A : Actor.Original P bits m σ)
      (admit : W J R V C) (ready : Ready V) (fast : Fast C)
      (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
      RawCert W Y (rawPlans J R hh fill pad e (originals q A)) (rawDevices C V hh fill pad e A)

inductive FlexCert (W : Permit P bits m q h L M B) (Y : FlexPolicy P bits m q σ) :
    Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ B z * budget q z) where
  | run {J : Series m q L M} {R : Decoders P bits m q h L B} (C : Locators R) (V : Engine J)
      (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
      (enc : ∀ z, (P z).DK → Bits (bits z)) (T : DerivedCode P bits m q σ)
      (admit : W J R V C) (ready : Ready V) (fast : Fast C)
      (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y T) :
      FlexCert W Y (flexPlans J R hh fill pad enc (Actor.tagged T))
        (flexDevices C V hh fill pad enc T)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

abbrev RawGames (W : Permit P bits m q h L M B)
    (Y : RawPolicy P bits m σ) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z)) :=
  OriginalTests S len (RawCert W Y) Y.unit e

abbrev FlexGames (W : Permit P bits m q h L M B)
    (Y : FlexPolicy P bits m q σ) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (enc : ∀ z, (P z).DK → Bits (bits z)) :=
  DerivedTests S len (FlexCert W Y) Y.unit enc

variable {W : Permit P bits m q h L M B} {C : Locators R} {V : Engine J}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pb : Short B)

section Original

variable {Y : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}

def rawGames (G : RawGames W Y S len e) : OriginalGames m q h B S e where
  len := len
  fastH := OriginalTests.Key (RawCert W Y) Y.unit
  fastE := OriginalTests.Cipher (RawCert W Y) Y.unit
  fastO := OriginalTests.Output (RawCert W Y) Y.unit
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se
  output := G.output

include pm pq ph pb

theorem raw_runs (G : RawGames W Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W J R V C) (ready : Ready V) (fast : Fast C) :
    (rawGames G).Runs (rawPlans J R hh fill pad e (originals q A)) := by
  have cert := RawCert.run (W := W) (Y := Y) C V hh fill pad e A admit ready fast base actor
  obtain ⟨p,pp,rule⟩ := ready
  obtain ⟨r,pr,cheap⟩ := fast
  obtain ⟨u,pu,active⟩ := actor.2
  obtain ⟨a,c,o⟩ := OriginalTests.permits (pb.mul (pq.add (PolyBound.const 1)).clog_two)
    ph (sizes_poly pm pq ph) (price_poly pm pq ph pp pr pu)
    Y.poly cert (raw_bounded C V hh fill pad e A cheap rule active)
  exact ⟨a,c,o⟩

end Original

section DerivedOutput

variable {Y : FlexPolicy P bits m q σ} {T : DerivedCode P bits m q σ}

def flexGames (G : FlexGames W Y S len enc) : DerivedGames m q h S enc where
  len := len
  fastH := DerivedTests.Key (FlexCert W Y) Y.unit
  fastE := DerivedTests.Cipher (FlexCert W Y) Y.unit
  uniformKey := G.uniformKey
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se

include pm pq ph pb

theorem flex_runs (G : FlexGames W Y S len enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y T) (admit : W J R V C) (ready : Ready V) (fast : Fast C) :
    (flexGames G).Runs (flexPlans J R hh fill pad enc (Actor.tagged T)) := by
  have cert := FlexCert.run (W := W) (Y := Y) C V hh fill pad enc T admit ready fast base actor
  obtain ⟨p,pp,rule⟩ := ready
  obtain ⟨r,pr,cheap⟩ := fast
  obtain ⟨u,pu,active⟩ := actor.2
  obtain ⟨a,c⟩ := DerivedTests.permits (pb.mul (pq.add (PolyBound.const 1)).clog_two)
    ph (sizes_poly pm pq ph) (price_poly pm pq ph pp pr pu)
    Y.poly cert (flex_bounded C V hh fill pad enc T cheap rule active)
  exact ⟨a,c⟩

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
