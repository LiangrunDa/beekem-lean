module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmStopEvents

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm.Family (States rawCode flexCode plainCode taggedCode)

open Programs (bits)
open Roster.Codes (series Windows)
open Meter.Actor (originals tagged RawPrice FlexPrice)
open Lottery (RawPolicy FlexPolicy)
open Proofs.BeeKEM.Security.Batch.Path
open Common.Compile (OriginalTests DerivedTests)
open Common.Route.Meter (RawCert FlexCert)
open Varying (height positive poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {n m r p u : Nat → Nat}

variable (test : ∀ z, Test (P z)) (width : ∀ z, Fin (m z+1)) (r p : Nat → Nat)

abbrev limit (m p r : Nat → Nat) := fun z ↦ budget (m z) (p z) (r z)
local notation "B" => bits n
local notation "M" => All.count m
local notation "Q" => limit m p r
local notation "σ" => States P M n
local notation "V" => Roster.Codes.check M Q

def plain : Warm.Family.Raw P M :=
  fun z ↦ program (test z) (width z) (r z) (p z)

def charged : Warm.Family.Tagged P M Q :=
  fun z _ ↦ ⟨plain test width r p z,0⟩

variable (speed : ∀ z sk, (test z sk).steps ≤ u z)

include speed

theorem fitting : Warm.Family.Fits (plain test width r p) Q (fun z ↦ u z + 6) :=
  fun z ↦ valid (test z) (width z) (r z) (p z) (speed z)

theorem fitting_tags : Warm.Family.FitsTags (charged test width r p) (fun z ↦ u z + 6) :=
  fun z _ ↦ ⟨Nat.zero_le _, valid (test z) (width z) (r z) (p z) (speed z)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (n z+1)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (n z+1)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}

variable (v : Dual.Consistent K S) (pm : PolyBound m) (pp : PolyBound p)
    (pr : PolyBound r) (pu : PolyBound u) (fixed : Dual.Fixed S ε) (small : Negligible ε)
include v pm pp pr pu fixed small

theorem raw_curve {X : RawPolicy P B M σ}
    (games : OriginalTests S len (RawCert V (rawCode (positive Q) (plain test width r p) Q) X)
      X.unit e)
    (base : X.base e fill pad) (permit : X.player (plainCode (plain test width r p) n)) :
    let A := originals Q (plainCode (plain test width r p) n)
    UniformSmall (fun z k ↦
      ENNReal.ofReal |Plain.rate (q := Q z) (positive Q z) (K z) (e z) (S z) (A z) k true -
        curve (test z) (r z) (p z) k (S z)|) ∧
      Reliable M Q (height Q) (positive Q) K e S A := by
  intro A
  have ok := fitting test width r p speed
  obtain ⟨close,reliable⟩ :=
    Warm.Family.raw_main (plain test width r p) v (pm.add (PolyBound.const 1))
      (budget_poly pm pp pr) (pu.add (PolyBound.const 6)) fixed small ok games base permit
  refine ⟨?_, reliable⟩
  refine Eq.mp (congrArg UniformSmall ?_) close
  funext z k
  have eq : Plain.rate (q := Q z) (positive Q z) (K z) (e z) (S z) (A z) k false =
      curve (test z) (r z) (p z) k (S z) := by
    dsimp only [A]
    rw [Warm.Family.raw_player _ ok z n]
    exact raw_rate (test z) (width z) (r z) (p z) _ (K z) (e z) k (S z) (v z) (speed z)
  rw [← eq]
  rfl

theorem flex_curve {X : FlexPolicy P B M Q σ}
    {enc : ∀ z, (P z).DK → Bits (n z+1)} {decode : ∀ z, Bits (n z+1) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : DerivedTests S len (FlexCert V (flexCode (positive Q) (charged test width r p)) X)
      X.unit enc)
    (base : X.base enc fill pad) (permit : X.player (taggedCode (charged test width r p) n)) :
    let A := tagged (taggedCode (charged test width r p) n)
    UniformSmall (fun z k ↦
      ENNReal.ofReal |Derived.rate (positive Q z) (K z) (e z) (enc z) (decode z)
        (S z) (A z) k true - curve (test z) (r z) (p z) k (S z)|) ∧
      Derived.Reliable M Q (height Q) (positive Q) K e S A enc decode := by
  intro A
  have ok := fitting_tags test width r p speed
  obtain ⟨close,reliable⟩ :=
    Warm.Family.flex_main (charged test width r p) v (pm.add (PolyBound.const 1))
      (budget_poly pm pp pr) (pu.add (PolyBound.const 6)) fixed small ok parse games base permit
  refine ⟨?_, reliable⟩
  refine Eq.mp (congrArg UniformSmall ?_) close
  funext z k
  have eq : Derived.rate (positive Q z) (K z) (e z) (enc z) (decode z) (S z) (A z) k false =
      curve (test z) (r z) (p z) k (S z) := by
    have acts : A z = fun _ ↦ (plain test width r p z).opening.act (n z) :=
      funext (Warm.Family.flex_player _ ok z n)
    rw [acts]
    exact flex_rate (test z) (width z) (r z) (p z) _ (K z) (e z) k (S z) (v z) (speed z) _ _
  rw [← eq]
  rfl

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop
