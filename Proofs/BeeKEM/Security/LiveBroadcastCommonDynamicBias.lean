module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Codes

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open Meter.Actor (originals tagged)
open Programs (bits)
open Lottery (RawPolicy FlexPolicy)
open Common.Compile (OriginalTests DerivedTests)
open Common.Route.Meter (RawCert FlexCert)
open Varying (height positive poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {n m limit r u : Nat → Nat}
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
local notation "Q" => Broadcast.Family.budget m limit r
local notation "B" => bits n
local notation "σ" => States P n m limit
local notation "V" => Family.engine (m := All.count m) (fun _ ↦ 0) m limit (Broadcast.Family.budget m limit r)

variable (sel : Initial P m limit) (tag : NamedTags P m limit r)
    (watch : Watches limit)

variable (v : Dual.Consistent K S) (pm : PolyBound m) (pl : PolyBound limit)
    (pr : PolyBound r) (pu : PolyBound u) (fixed : Dual.Fixed S ε) (small : Negligible ε)

include v pm pl pr pu fixed small

theorem raw_curve {X : RawPolicy P B M σ} (fit : Speed P m limit sel u)
    (games : OriginalTests S len (RawCert V (rawCode sel (height Q)) X) X.unit e)
    (base : X.base e fill pad) (permit : X.player (plain P n m limit r sel watch (fun _ ↦ id))) :
    let A := original (r := r) (n := n) sel watch
    UniformSmall (fun z k ↦ ENNReal.ofReal |Plain.rate (q := Q z) (positive Q z)
      (K z) (e z) (S z) (A z) k true - Machine.ideal (r z) k|) ∧
      Reliable M Q (height Q) (positive Q) K e S A := by
  dsimp only
  rw [← raw_rate (r := r) sel watch (positive Q) K e S]
  exact raw_main sel watch (fun _ ↦ id) v pm pl pr pu fixed small fit games base permit

theorem flex_curve {X : FlexPolicy P B M Q σ} (fit : TagSpeed P m limit r tag u)
    {enc : ∀ z, (P z).DK → Bits (n z+1)} {decode : ∀ z, Bits (n z+1) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : DerivedTests S len (FlexCert V (flexCode tag (height Q)) X) X.unit enc)
    (base : X.base enc fill pad) (permit : X.player (announced P n m limit r tag watch (fun _ ↦ id))) :
    let A := exported (n := n) tag watch
    UniformSmall (fun z k ↦ ENNReal.ofReal |Derived.rate (positive Q z) (K z) (e z)
      (enc z) (decode z) (S z) (A z) k true - Machine.ideal (r z) k|) ∧
      Derived.Reliable M Q (height Q) (positive Q) K e S A enc decode := by
  dsimp only
  rw [← flex_rate tag watch (positive Q) K e S enc decode]
  exact flex_main tag watch (fun _ ↦ id) v pm pl pr pu fixed small fit parse games base permit

end Codes
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
