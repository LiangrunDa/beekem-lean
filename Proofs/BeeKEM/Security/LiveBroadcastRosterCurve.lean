module

public import Proofs.BeeKEM.Security.LiveBroadcastRosterMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Codes

open Dynamic.Picker (Selector Memory)
open Programs (bits)
open Meter.Actor (originals tagged RawPrice FlexPrice)
open Common.Route (Initial Tags)
open Lottery (RawPolicy FlexPolicy)
open Proofs.BeeKEM.Security.Batch.Path
open Common.Compile (OriginalTests DerivedTests)
open Common.Route.Meter (RawCert FlexCert)
open Varying (height positive poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {n m limit q u : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (n z+1)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (n z+1)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}

local notation "B" => bits n
local notation "σ" => States P n m limit

variable (plan : Tables m limit) (sel : Selectors P m limit)
    (tag : Headers P m limit q) (a : ∀ z, User (m z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (pu : PolyBound u)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (fit : Fits q plan)

include v pm pq pu fixed small fit

theorem raw_curve {X : RawPolicy P B m σ}
    (same : Regular plan sel a) (speed : Speed sel u)
    (games : OriginalTests S len (RawCert (check m q) (rawCode q (height q) plan sel a) X) X.unit e)
    (base : X.base e fill pad) (permit : X.player (plain n plan sel (fun _ ↦ id))) :
    let A := originals q (plain n plan sel (fun _ ↦ id))
    UniformSmall (fun z k ↦
      let D := generate (m z) (q z) _ (positive q z) (K z) (e z)
      ENNReal.ofReal |Plain.rate (q := q z) (positive q z) (K z) (e z) (S z) (A z) k true -
        weighted (plan z) (fun _ ↦ sel z) D k (draws (S z) _ _ _)|) ∧
      Reliable m q (height q) (positive q) K e S A := by
  intro A
  obtain ⟨close, reliable⟩ :=
    raw_main plan sel a (fun _ ↦ id) v pm pq pu fixed small fit same speed games base permit
  refine ⟨?_, reliable⟩
  refine Eq.mp (congrArg UniformSmall ?_) close
  funext z k
  let D := generate (m z) (q z) _ (positive q z) (K z) (e z)
  have eq : Plain.rate (q := q z) (positive q z) (K z) (e z) (S z) (A z) k false =
      weighted (plan z) (fun _ ↦ sel z) D k (draws (S z) _ _ _) := by
    rw [Plain.rate, ← Data.original]
    exact probability (plan z) (fun _ ↦ sel z) D Data.unchanged k (fit z) _
  dsimp only
  rw [← eq]
  rfl

theorem flex_curve {X : FlexPolicy P B m q σ}
    (same : Consistent q plan tag) (speed : Time q tag u)
    {enc : ∀ z, (P z).DK → Bits (n z+1)} {decode : ∀ z, Bits (n z+1) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : DerivedTests S len (FlexCert (check m q) (flexCode q (height q) plan tag) X) X.unit enc)
    (base : X.base enc fill pad) (permit : X.player (announced q n plan tag (fun _ ↦ id))) :
    let A := tagged (announced q n plan tag (fun _ ↦ id))
    UniformSmall (fun z k ↦
      let D := generate (m z) (q z) _ (positive q z) (K z) (e z)
      ENNReal.ofReal |Derived.rate (positive q z) (K z) (e z) (enc z) (decode z)
        (S z) (A z) k true - weighted (plan z) (fun x ↦ tag z (Derived.tags x))
          D k (draws (S z) _ _ _)|) ∧
      Derived.Reliable m q (height q) (positive q) K e S A enc decode := by
  intro A
  obtain ⟨close, reliable⟩ :=
    flex_main plan tag (fun _ ↦ id) v pm pq pu fixed small fit same speed parse games base permit
  refine ⟨?_, reliable⟩
  refine Eq.mp (congrArg UniformSmall ?_) close
  funext z k
  let D := generate (m z) (q z) _ (positive q z) (K z) (e z)
  have eq : Derived.rate (positive q z) (K z) (e z) (enc z) (decode z) (S z) (A z) k false =
      weighted (plan z) (fun x ↦ tag z (Derived.tags x)) D k (draws (S z) _ _ _) :=
    probability (plan z) (fun x ↦ tag z (Derived.tags x)) D
      (Derived.transform (enc z) (decode z)) k (fit z) (draws (S z) _ _ _)
  dsimp only
  rw [← eq]
  rfl

end Codes
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster
