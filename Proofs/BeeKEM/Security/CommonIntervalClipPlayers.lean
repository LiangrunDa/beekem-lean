module

public import Proofs.BeeKEM.Security.CommonIntervalClipPermit
public import Proofs.BeeKEM.Security.LiveBroadcastWarmValid

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span.Charge

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Growing.RepeatedRecovery.Broadcast.CommonRound
open Growing.RepeatedRecovery.Broadcast.CommonRound.Roster
open Programs (bits)
open Cost (Tick)
open Select.Meter.Actor (originals)
open Lottery (RawPolicy FlexPolicy)
open Varying (height positive poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {n m q u : Nat → Nat}

def owner (A : Warm.Family.Raw P m) (z : Nat) := (A z).founder

def owners (A : Warm.Family.Tagged P m q) (z : Nat)
    (t : Tags (P z) (q z)) : Tick (User (m z)) :=
  ⟨(A z t).value.founder, (A z t).steps+1⟩

theorem counted_raw (A : Warm.Family.Raw P m) (ok : Warm.Family.Fits A q u) (z : Nat)
    (n : Nat → Nat) :
    Counted (owner A z) (q z) (originals q (Warm.Family.plainCode A n) z) := by
  rw [Warm.Family.raw_player A ok z n]
  exact AdaptiveStops.counted ⟨(A z).opening.plan,(A z).vote,(ok z).fits,rfl⟩

theorem counted_flex (A : Warm.Family.Tagged P m q) (ok : Warm.Family.FitsTags A u)
    (z : Nat) (n : Nat → Nat) (t : Tags (P z) (q z)) :
    Counted (owners A z t).value (q z)
      (Select.Meter.Actor.tagged (Warm.Family.taggedCode A n) z t) := by
  rw [Warm.Family.flex_player A ok z n t]
  exact AdaptiveStops.counted
    ⟨(A z t).value.opening.plan,(A z t).value.vote,(ok z t).2.fits,rfl⟩

variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (n z + 1)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (n z + 1)}
    {enc : ∀ z, (P z).DK → Bits (n z + 1)} {decode : ∀ z, Bits (n z + 1) → (P z).SK}
    (valid : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (pu : PolyBound u)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

include valid pm pq pu fixed small

local notation "B" => bits n
local notation "σ" => Warm.Family.States P m n

theorem raw_warm {Y : RawPolicy P B m σ} (A : Warm.Family.Raw P m)
    (ok : Warm.Family.Fits A q u)
    (G : Auto.Meter.RawSingle (positive q) (original P B q (owner A)) Y S len e)
    (base : Y.base e fill pad) (actor : Y.player (Warm.Family.plainCode A n)) :
    let X := originals q (Warm.Family.plainCode A n)
    UniformSmall (advantage m q (height q) (positive q) K e S X) ∧
      Reliable m q (height q) (positive q) K e S X :=
  raw valid pm pq (poly_height pq) fixed small (fun _ ↦ Nat.lt_succ_self _)
    (owner A) (fun z ↦ counted_raw A ok z n) G base
    (Warm.Family.raw_permits A pq pu ok actor)

theorem flex_warm {Y : FlexPolicy P B m q σ} (A : Warm.Family.Tagged P m q)
    (ok : Warm.Family.FitsTags A u) (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : Auto.Meter.FlexSingle (positive q) (exported P B q (owners A)) Y S len enc)
    (base : Y.base enc fill pad) (actor : Y.player (Warm.Family.taggedCode A n)) :
    let X := Select.Meter.Actor.tagged (Warm.Family.taggedCode A n)
    UniformSmall (Derived.advantage m q (height q) (positive q) K e S X enc decode) ∧
      Derived.Reliable m q (height q) (positive q) K e S X enc decode :=
  flex valid pm pq (poly_height pq) fixed small (fun _ ↦ Nat.lt_succ_self _)
    (owners A) (pu.add (PolyBound.const 1)) (fun z t ↦ Nat.succ_le_succ (ok z t).1)
    (fun z ↦ counted_flex A ok z n) parse G base (Warm.Family.flex_permits A pq pu ok actor)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span.Charge
