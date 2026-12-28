module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Programs

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open Lottery (RawPolicy FlexPolicy)
open Meter.Actor (originals tagged)
open Common.Compile (OriginalGames DerivedGames)
open Varying (height positive poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {n m p r : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (n z+1)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (n z+1)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}

local notation "M" => All.count m
local notation "Q" => Broadcast.Family.budget m p r
local notation "B" => bits n
local notation "σ" => States P n m
local notation "V" => Family.engine (m := All.count m) (fun _ ↦ 0) p m (Broadcast.Family.budget m p r)

variable (watch : Nat → Watch)
    (v : Dual.Consistent K S) (pm : PolyBound m) (pp : PolyBound p) (pr : PolyBound r)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

include v pm pp pr fixed small

theorem raw_curve {X : RawPolicy P B M σ}
    (games : OriginalGames (h := height Q) S len V X e) (base : X.base e fill pad)
    (permit : X.player (plain P n m p r watch (fun _ ↦ id))) :
    let A := original P n m p r watch
    UniformSmall (fun z k ↦ ENNReal.ofReal |Plain.rate (q := Q z) (positive Q z)
      (K z) (e z) (S z) (A z) k true - Machine.ideal (r z) k|) ∧
      Reliable M Q (height Q) (positive Q) K e S A := by
  dsimp only
  rw [← raw_rate (positive Q) K e S watch m p r]
  exact raw_main watch (fun _ ↦ id) v pm pp pr fixed small games base permit

theorem flex_curve {X : FlexPolicy P B M Q σ}
    {enc : ∀ z, (P z).DK → Bits (n z+1)} {decode : ∀ z, Bits (n z+1) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : DerivedGames (h := height Q) S len V X enc)
    (base : X.base enc fill pad) (permit : X.player (announced P n m p r watch (fun _ ↦ id))) :
    let A := exported P n m p r watch
    UniformSmall (fun z k ↦ ENNReal.ofReal |Derived.rate (positive Q z) (K z) (e z)
      (enc z) (decode z) (S z) (A z) k true - Machine.ideal (r z) k|) ∧
      Derived.Reliable M Q (height Q) (positive Q) K e S A enc decode := by
  dsimp only
  rw [← flex_rate (positive Q) K e S watch enc decode m p r]
  exact flex_main watch (fun _ ↦ id) v pm pp pr fixed small parse games base permit

end Programs
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
