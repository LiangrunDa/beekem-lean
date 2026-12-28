module

public import Proofs.BeeKEM.Security.CommonIntervalClipRelabel

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared

open MeasureTheory IdealSecret Batch.Path
open Growing.RepeatedRecovery.Broadcast.CommonRound
open Growing.RepeatedRecovery.Broadcast.CommonRound.Roster
open Programs (bits)
open Prefix.Span.Charge (owners owner)
open Select.Meter.Actor (originals)
open Lottery (RawPolicy FlexPolicy)
open Varying (height positive poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {n m q u : Nat → Nat}

def countRaw (A : Warm.Family.Raw P m) (n q : Nat → Nat) :
    PlainRoutes P (fun _ ↦ Nat) (bits n) m q :=
  counting P (bits n) q (windows m q) (fun z _ ↦ ⟨owner A z,1⟩)

def countFlex (A : Warm.Family.Tagged P m q) (n : Nat → Nat) :
    TagRoutes P (fun _ ↦ Nat) (bits n) m q :=
  counting P (bits n) q (windows m q) (owners A)

theorem bounded_raw (A : Warm.Family.Raw P m) (ok : Warm.Family.Fits A q u)
    (z : Nat) (n : Nat → Nat) :
    Bounded (owner A z) (q z) (size (m z) (q z)) (originals q (Warm.Family.plainCode A n) z) := by
  rw [Warm.Family.raw_player A ok z n]
  exact Bounded.warm ⟨(A z).opening.plan,(A z).vote,(ok z).fits,rfl⟩

theorem bounded_flex (A : Warm.Family.Tagged P m q) (ok : Warm.Family.FitsTags A u)
    (z : Nat) (n : Nat → Nat) (t : Tags (P z) (q z)) :
    Bounded (owners A z t).value (q z) (size (m z) (q z))
      (Select.Meter.Actor.tagged (Warm.Family.taggedCode A n) z t) := by
  rw [Warm.Family.flex_player A ok z n t]
  exact Bounded.warm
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
    (G : Meter.RawSingle (positive q) (plain (countRaw A n q) (widths m q)) Y S len e)
    (base : Y.base e fill pad) (actor : Y.player (Warm.Family.plainCode A n)) :
    let Z := originals q (Warm.Family.plainCode A n)
    UniformSmall (advantage m q (height q) (positive q) K e S Z) ∧
      Reliable m q (height q) (positive q) K e S Z ∧
      UniformSmall (Growth.rawExcess m q (height q) (positive q) K e S Z) := by
  have ready : Ready (countRaw A n q) := counting_ready pm pq (PolyBound.const 1) (fun _ _ ↦ le_rfl)
  refine raw valid pm pq (poly_height pq) (windows_poly pq) fixed small (fun _ ↦ Nat.lt_succ_self _)
    ready ?_ G base (Warm.Family.raw_permits A pq pu ok actor)
  apply of_checked
  exact fun z k _ ↦ rank_checked (A := fun _ ↦ originals q (Warm.Family.plainCode A n) z)
    _ _ (S z) (fun _ ↦ owner A z) (fun _ ↦ bounded_raw A ok z n) (size_pos _ _)

theorem flex_warm {Y : FlexPolicy P B m q σ} (A : Warm.Family.Tagged P m q)
    (ok : Warm.Family.FitsTags A u) (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : Meter.FlexSingle (positive q) (tagged (countFlex A n) (widths m q)) Y S len enc)
    (base : Y.base enc fill pad) (actor : Y.player (Warm.Family.taggedCode A n)) :
    let Z := Select.Meter.Actor.tagged (Warm.Family.taggedCode A n)
    UniformSmall (Derived.advantage m q (height q) (positive q) K e S Z enc decode) ∧
      Derived.Reliable m q (height q) (positive q) K e S Z enc decode ∧
      UniformSmall (Growth.flexExcess m q (height q) (positive q) K e S Z enc decode) := by
  have ready : Ready (countFlex A n) := counting_ready pm pq (pu.add (PolyBound.const 1))
    (fun z t ↦ Nat.succ_le_succ (ok z t).1)
  refine flex valid pm pq (poly_height pq) (windows_poly pq) fixed small (fun _ ↦ Nat.lt_succ_self _)
    ready parse ?_ G base (Warm.Family.flex_permits A pq pu ok actor)
  apply of_checked
  exact fun z k _ ↦ rank_checked _ _ (S z) (fun t ↦ (owners A z t).value)
    (bounded_flex A ok z n) (size_pos _ _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared
