module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealKits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Coded

open Common.Route.Adaptive.Prefix
open Meter.Actor (originals tagged)
open OpeningReads.Family (BitsN)
open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {m n q h u : Nat → Nat} (A : Raw P n m) (D : Tagged P n m q)

open Lottery (RawPolicy FlexPolicy)
open Auto.Meter (RawPermit FlexPermit RawSingle FlexSingle)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (n z+1)}
    {S : ∀ z, Sources (P z) Unit}
    {enc : ∀ z, (P z).DK → Bits (n z+1)} {decode : ∀ z, Bits (n z+1) → (P z).SK}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (n z+1)}
    {len : ∀ z, (P z).SK → Nat}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pu : PolyBound u) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include v pm pq ph pu fixed small room

theorem raw_main {W : RawPermit P (BitsN n) m q (fun _ ↦ 1)}
    {Y : RawPolicy P (BitsN n) m (States P n m)}
    (ok : Fits A q u) (G : RawSingle hh W Y S len e) (base : Y.base e fill pad)
    (actor : Y.player (plainCode A)) (admit : W _ (plainKit A q)) :
    let B := OpeningReads.Family.raw (fun z ↦ (A z).design)
    UniformSmall (advantage m q h hh K e S B) ∧ Reliable m q h hh K e S B ∧
      UniformSmall (Growth.rawExcess m q h hh K e S B) := by
  dsimp only
  rw [← raw_actor A ok]
  exact Auto.Meter.raw_rare v pm pq ph (PolyBound.const 1) fixed small room (raw_rare A ok)
    G base (raw_permits A pq pu ok actor) admit (raw_kit A pm pq pu ok)

theorem flex_main {W : FlexPermit P (BitsN n) m q (fun _ ↦ 1)}
    {Y : FlexPolicy P (BitsN n) m q (States P n m)}
    (ok : FitsTags D u) (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexSingle hh W Y S len enc) (base : Y.base enc fill pad)
    (actor : Y.player (taggedCode D)) (admit : W _ (taggedKit D)) :
    let B := OpeningReads.Family.flex (fun z t ↦ (D z t).value.design)
    UniformSmall (Derived.advantage m q h hh K e S B enc decode) ∧
      Derived.Reliable m q h hh K e S B enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S B enc decode) := by
  dsimp only
  rw [← flex_actor D ok]
  exact Auto.Meter.flex_rare v pm pq ph (PolyBound.const 1) fixed small room parse (flex_rare D ok)
    G base (flex_permits D pq pu ok actor) admit (flex_kit D pm pq pu ok)

end Coded

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
