module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicCatalog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Codes

open Lottery (RawPolicy FlexPolicy)
open Meter.Actor (RawPrice FlexPrice)
open Programs (bits)

variable (P : Nat → Suite) (n m limit r : Nat → Nat)

local notation "M" => All.count m
local notation "Q" => Broadcast.Family.budget m limit r
local notation "B" => bits n

abbrev States := fun z ↦ Picker.Memory (P z) (n z) (M z) (limit z)
abbrev Initial := ∀ z, Picker.Selector (P z) (M z) (limit z)
abbrev NamedTags := ∀ z, (Wide.Slot (Q z) → (P z).PK) → Picker.Selector (P z) (M z) (limit z)
abbrev Watches := ∀ z, Fin (limit z + 1) → Watch

local notation "σ" => States P n m limit

variable (sel : Initial P m limit) (tag : NamedTags P m limit r)
    (watch : Watches limit) (vote : Nat → Bool → Bool)

def plain : Meter.Actor.Original P B M σ :=
  fun z ↦ Picker.program 0 (All.second (m z)) (All.guests (m z)) (n z) (r z)
    (sel z) (watch z) (vote z)

def announced : Meter.Actor.DerivedCode P B M Q σ :=
  fun z ids ↦ ⟨Picker.program 0 (All.second (m z)) (All.guests (m z)) (n z) (r z)
    (tag z ids) (watch z) (vote z), 1⟩

def charge (u : Nat → Nat) := fun z ↦ Picker.charge (u z) (Programs.charge m limit r z)

theorem charge_poly {m limit r u : Nat → Nat} (pm : PolyBound m)
    (pl : PolyBound limit) (pr : PolyBound r) (pu : PolyBound u) :
    PolyBound (charge m limit r u) :=
  Picker.charge_poly pu (Programs.charge_poly pm pl pr)

def Speed (u : Nat → Nat) := ∀ z pk, (sel z pk).steps ≤ u z
def TagSpeed (u : Nat → Nat) := ∀ z ids pk, (tag z ids pk).steps ≤ u z

theorem within_plain {u : Nat → Nat} (fits : Speed P m limit sel u) :
    RawPrice Q (charge m limit r u) (plain P n m limit r sel watch vote) := by
  intro z
  have bound := Picker.program_within (a := 0) (b := All.second (m z)) (xs := All.guests (m z))
    (r := r z) (sel z) (watch z) (vote z) le_rfl (n z) (fits z)
  rw [All.size] at bound
  exact bound

theorem within_tagged {u : Nat → Nat} (fits : TagSpeed P m limit r tag u) :
    FlexPrice (charge m limit r u) (announced P n m limit r tag watch vote) := by
  intro z ids
  constructor
  · change 1 ≤ u z + Programs.charge m limit r z + 5
    omega
  · have bound := Picker.program_within (a := 0) (b := All.second (m z)) (xs := All.guests (m z))
      (r := r z) (tag z ids) (watch z) (vote z) le_rfl (n z) (fits z ids)
    rw [All.size] at bound
    exact bound

theorem behavior (z : Nat) :
    Policy 0 (m z) (Picker.choice (sel z))
      (Meter.Actor.originals Q (plain P n m limit r sel watch vote) z) := by
  have ok := Picker.program_policy (r := r z) (sel z) (watch z) (vote z)
    le_rfl (n z) (All.distinct (m z))
  rw [All.size] at ok
  exact ok

theorem behavior_tagged (z : Nat) (ids) :
    Policy 0 (m z) (Picker.choice (tag z ids))
      (Meter.Actor.tagged (announced P n m limit r tag watch vote) z ids) := by
  have ok := Picker.program_policy (r := r z) (tag z ids) (watch z) (vote z)
    le_rfl (n z) (All.distinct (m z))
  rw [All.size] at ok
  exact ok

variable {u : Nat → Nat} (pm : PolyBound m) (pl : PolyBound limit)
    (pr : PolyBound r) (pu : PolyBound u)

include pm pl pr pu

theorem raw_permits {X : RawPolicy P B M σ} (fit : Speed P m limit sel u)
    (permit : X.player (plain P n m limit r sel watch vote)) :
    RawPolicy.Allowed X Q (plain P n m limit r sel watch vote) :=
  ⟨permit, _, charge_poly pm pl pr pu, within_plain _ _ _ _ _ _ _ _ fit⟩

theorem flex_permits {X : FlexPolicy P B M Q σ} (fit : TagSpeed P m limit r tag u)
    (permit : X.player (announced P n m limit r tag watch vote)) :
    FlexPolicy.Allowed X (announced P n m limit r tag watch vote) :=
  ⟨permit, _, charge_poly pm pl pr pu, within_tagged _ _ _ _ _ _ _ _ fit⟩

end Codes
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
