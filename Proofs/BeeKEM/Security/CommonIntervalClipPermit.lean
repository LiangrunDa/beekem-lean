module

public import Proofs.BeeKEM.Security.CommonIntervalClipCost
public import Proofs.BeeKEM.Security.CommonCostAutoSingle

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span.Charge

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Cost (Tick)
open Lottery (RawPolicy FlexPolicy)
open Select.Meter.Actor (DerivedCode originals)
open scoped ENNReal

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h v : Nat → Nat}

def plain (P : Nat → Suite) (bits q : Nat → Nat) (founder : ∀ z, User (m z)) :
    Auto.Meter.PlainKit P (fun _ ↦ Nat) bits m q (fun z ↦ q z + 2) :=
  suite P bits q (fun z _ ↦ ⟨founder z,1⟩)

def original (P : Nat → Suite) (bits q : Nat → Nat) (founder : ∀ z, User (m z)) :
    Auto.Meter.RawPermit P bits m q (fun z ↦ q z + 2) :=
  fun _ B ↦ HEq B (plain P bits q founder)

def exported (P : Nat → Suite) (bits q : Nat → Nat)
    (founder : ∀ z, Tags (P z) (q z) → Tick (User (m z))) :
    Auto.Meter.FlexPermit P bits m q (fun z ↦ q z + 2) :=
  fun _ B ↦ HEq B (suite P bits q founder)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {S : ∀ z, Sources (P z) Unit}
    {len : ∀ z, (P z).SK → Nat}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (valid : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
include valid pm pq ph fixed small room

theorem raw {Y : RawPolicy P bits m σ} {A : Select.Meter.Actor.Original P bits m σ}
    (founder : ∀ z, User (m z))
    (run : ∀ z, Counted (founder z) (q z) (originals q A z))
    (G : Auto.Meter.RawSingle hh (original P bits q founder) Y S len e)
    (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) := by
  have cheap : Auto.Meter.Fast (plain P bits q founder) :=
    fast pm pq (PolyBound.const 1) (fun _ _ ↦ le_rfl)
  have allow : original P bits q founder (fun _ ↦ Nat) (plain P bits q founder) := HEq.rfl
  have compiled := Auto.Meter.raw_runs (B := plain P bits q founder)
    pm pq ph (pq.add (PolyBound.const 2)) G base actor allow cheap
  unfold plain at compiled
  rw [scheme] at compiled
  exact raw_secure (A := originals q A) (hh := hh) (fill := fill) (pad := pad)
    valid pm pq ph fixed small room founder run (Auto.Meter.rawSingle G) compiled

theorem flex {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (founder : ∀ z, Tags (P z) (q z) → Tick (User (m z))) (pv : PolyBound v)
    (cost : ∀ z tag, (founder z tag).steps ≤ v z)
    (run : ∀ z tag, Counted (founder z tag).value (q z) (Select.Meter.Actor.tagged A z tag))
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : Auto.Meter.FlexSingle hh (exported P bits q founder) Y S len enc)
    (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y A) :
    UniformSmall (Derived.advantage m q h hh K e S (Select.Meter.Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Select.Meter.Actor.tagged A) enc decode := by
  have cheap : Auto.Meter.Fast (suite P bits q founder) := fast pm pq pv cost
  have allow : exported P bits q founder (fun _ ↦ Nat) (suite P bits q founder) := HEq.rfl
  have compiled := Auto.Meter.flex_runs (C := suite P bits q founder)
    pm pq ph (pq.add (PolyBound.const 2)) G base actor allow cheap
  rw [scheme] at compiled
  exact flex_secure (A := Select.Meter.Actor.tagged A) (hh := hh) (fill := fill) (pad := pad)
    valid pm pq ph fixed small room (fun z t ↦ (founder z t).value) run parse
    (Auto.Meter.flexSingle G) compiled

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span.Charge
