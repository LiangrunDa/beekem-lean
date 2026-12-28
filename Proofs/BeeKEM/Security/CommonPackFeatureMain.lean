module

public import Proofs.BeeKEM.Security.CommonPackFeatureReach
public import Proofs.BeeKEM.Security.CommonPackFeatureBank
public import Proofs.BeeKEM.Security.CommonPackCostMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature.Schema

open IdealSecret
open Select.Meter (Actor)
open Select.Meter.Actor (DerivedCode originals)
open Lottery (RawPolicy FlexPolicy)
open Meter.Bundle (Class RawGames FlexGames)
open MeasureTheory SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {σ : Nat → Type} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h B W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable (D : Schema m q B W) {Z : Class m q B}
    {V : D.Programs} {U : Compile.Readers D.use}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    {len : ∀ z, (P z).SK → Nat}
    (v : Dual.Consistent K S) (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (fast : D.Fast V) (access : Meter.AccessFast U)
    (admit : ∀ T, Z (D.schedule T) (D.bundle T V U))
    {skip : Exclusions P m q h}
    (rare : UniformSmall (fun z k ↦ draws (S z) (m z) (q z) (h z) (skip z k)))

include v pn pm pq ph pb fixed small room fast access admit rare

theorem raw_main {Y : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (reads : ∀ z k, 1 ≤ k → Public.Reads (fun a c ↦ D.use z k a c = true) (originals q A z))
    (sample : D.Small hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) skip)
    (G : RawGames h Z Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  obtain ⟨T,ok⟩ := (D.rare_iff_small hh K e S _ _).mpr ⟨skip,rare,sample⟩
  exact (D.bundle T V U).raw_rare v pn pm pq ph pb fixed small room
    (D.cheap T pq fast access) (fun z k hk _ ↦ reads z k hk) ok G base actor (admit T)

theorem flex_main {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (reads : ∀ z k, 1 ≤ k → ∀ t,
      Public.Reads (fun a c ↦ D.use z k a c = true) (Actor.tagged A z t))
    (sample : D.Small hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) skip)
    (G : FlexGames h Z Y S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y A) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  obtain ⟨T,ok⟩ := (D.rare_iff_small hh K e S _ _).mpr ⟨skip,rare,sample⟩
  exact (D.bundle T V U).flex_rare v pn pm pq ph pb fixed small room
    (D.cheap T pq fast access) parse reads ok G base actor (admit T)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature.Schema
