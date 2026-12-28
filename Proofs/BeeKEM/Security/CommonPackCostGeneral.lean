module

public import Proofs.BeeKEM.Security.CommonPackCostPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Select.Meter (Actor)
open Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Compile (Engine)
open Lottery (Short RawPolicy FlexPolicy)

open MeasureTheory SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h L M B p r u : Nat → Nat}
    {J : Series m q L M} {R : Decoders P bits m q h L B}

structure Certified (C : Locators R) (J : Series m q L M) (hh : ∀ z, 0 < h z)
    (g : ∀ z, MapKey (P z) (bits z)) (fill : ∀ z, (P z).SK)
    (A : Derived.Actors P bits m q) (pad : ∀ z, Bits (bits z)) : Prop where
  fast : Fast C
  correct : ∀ z k, 1 ≤ k → Conforms (R z k)
    (active (J z k) (hh z) (g z) (fill z) (A z) (pad z))

namespace Certified

variable {hh : ∀ z, 0 < h z} {g : ∀ z, MapKey (P z) (bits z)}
    {fill : ∀ z, (P z).SK} {A : Derived.Actors P bits m q} {pad : ∀ z, Bits (bits z)}
    {C : Locators R}

theorem of_complete (fast : Fast C)
    (ok : ∀ z k, 1 ≤ k → Complete (R z k)
      (active (J z k) (hh z) (g z) (fill z) (A z) (pad z))) :
    Certified C J hh g fill A pad :=
  ⟨fast,fun z k hk ↦ (ok z k hk).conforms⟩

theorem of_safe (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (fast : Fast C)
    (ok : ∀ z k, 1 ≤ k → SafeComplete (R z k)
      (active (J z k) (hh z) (g z) (fill z) (A z) (pad z))) :
    Certified (verify C e) J hh g fill A pad :=
  ⟨verify_fast C e pn pm pq ph fast,fun z k hk ↦ (ok z k hk).checked_conforms (e z)⟩

end Certified

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Residual

variable {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞} {factor : Nat → Nat}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {W : Permit P bits m q h L M B} {C : Locators R} {V : Engine J}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pb : Short B) (pc : PolyBound factor) (positive : ∀ z, 0 < M z)
    (size : ∀ z, B z = M z * factor z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)

include v pm pq ph pb pc positive size fixed small room

theorem raw_main {Y : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (valid : ∀ z k, 1 ≤ k → ∃ use, Sound (J z k) use ∧ Public.Reads use (originals q A z))
    (ok : Certified C J hh (fun z ↦ plain (e z)) fill (fun z _ ↦ originals q A z) pad)
    (G : RawGames W Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W J R V C) (ready : Ready V)
    (rest : UniformSmall (magnitude (rawPart q (rules J) hh K e S (originals q A)))) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  Pack.raw_main v pm pq ph pc positive size fixed small room (Actor.originals_limit q A)
    valid ok.correct (rawGames G) (raw_runs pm pq ph pb G base actor admit ready ok.fast) rest

theorem flex_main {Y : FlexPolicy P bits m q σ} {T : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (valid : ∀ z k, 1 ≤ k → ∃ use, Sound (J z k) use ∧ ∀ t, Public.Reads use (Actor.tagged T z t))
    (ok : Certified C J hh (fun z ↦ derived (enc z)) fill (Actor.tagged T) pad)
    (G : FlexGames W Y S len enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y T) (admit : W J R V C) (ready : Ready V)
    (rest : UniformSmall (magnitude (flexPart (rules J) hh K e S (Actor.tagged T) enc decode))) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged T) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged T) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged T) enc decode) :=
  Pack.flex_main v pm pq ph pc positive size fixed small room parse (Actor.tagged_limit T)
    valid ok.correct (flexGames G) (flex_runs pm pq ph pb G base actor admit ready ok.fast) rest

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
