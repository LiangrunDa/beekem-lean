module

public import Proofs.BeeKEM.Security.CommonCostBitPrograms

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Measured.Programs

open MeasureTheory IdealSecret Wide Wide.Select
open _root_.Proofs.BeeKEM.Security.Batch.Path
open Common.Route.Adaptive.Prefix
open Lottery (RawPolicy FlexPolicy)
open Meter.Actor (originals tagged)
open Varying (height positive poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {bits m p r : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}

local notation "M" => All.count m
local notation "Q" => Broadcast.Family.budget m p r
local notation "σ" => States P bits m

variable (watch : Nat → Watch) (choose : ∀ z, Choice (m z) (bits z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pp : PolyBound p) (pr : PolyBound r)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

include v pm pp pr fixed small

theorem raw_main {Y : RawPolicy P bits M σ}
    (G : Auto.Meter.RawSingle (positive Q)
      (Span.Charge.original (m := M) P bits Q (fun _ ↦ 0)) Y S len e)
    (base : Y.base e fill pad) (permit : Y.player (plain P p r watch choose)) :
    let A := originals Q (plain P p r watch choose)
    (∀ z, Public.ReadsBits (A z) 1) ∧ UniformSmall (advantage M Q (height Q) (positive Q) K e S A) ∧
      Reliable M Q (height Q) (positive Q) K e S A ∧
      UniformSmall (Growth.rawExcess M Q (height Q) (positive Q) K e S A) := by
  have pq := Broadcast.Family.polynomial pm pp pr
  have ok := Span.Charge.raw (A := plain P p r watch choose)
    v (pm.add (PolyBound.const 1)) pq (poly_height pq) fixed small (fun _ ↦ Nat.lt_succ_self _)
    (fun _ ↦ 0) (counted P p r watch choose) G base
    (raw_permits P p r watch choose pm pp pr permit)
  exact ⟨reads_plain P p r watch choose,ok.1,ok.2,Growth.raw_score ok⟩

theorem flex_main {Y : FlexPolicy P bits M Q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : Auto.Meter.FlexSingle (positive Q)
      (Span.Charge.exported (m := M) P bits Q (fun _ _ ↦ ⟨0,1⟩)) Y S len enc)
    (base : Y.base enc fill pad) (permit : Y.player (announced P p r watch choose)) :
    let A := tagged (announced P p r watch choose)
    (∀ z t, Public.ReadsBits (A z t) 1) ∧
      UniformSmall (Derived.advantage M Q (height Q) (positive Q) K e S A enc decode) ∧
      Derived.Reliable M Q (height Q) (positive Q) K e S A enc decode ∧
      UniformSmall (Growth.flexExcess M Q (height Q) (positive Q) K e S A enc decode) := by
  have pq := Broadcast.Family.polynomial pm pp pr
  have ok := Span.Charge.flex (A := announced P p r watch choose)
    v (pm.add (PolyBound.const 1)) pq (poly_height pq) fixed small (fun _ ↦ Nat.lt_succ_self _)
    (fun _ _ ↦ ⟨0,1⟩) (PolyBound.const 1) (fun _ _ ↦ le_rfl)
    (counted_tagged P p r watch choose) parse G base
    (flex_permits P p r watch choose pm pp pr permit)
  exact ⟨reads_tagged P p r watch choose,ok.1,ok.2,Growth.flex_score ok⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Measured.Programs
