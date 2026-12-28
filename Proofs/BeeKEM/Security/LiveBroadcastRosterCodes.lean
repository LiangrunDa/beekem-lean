module

public import Proofs.BeeKEM.Security.LiveBroadcastRosterLaw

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

abbrev Tables (m limit : Nat → Nat) :=
  ∀ z, Fin (limit z+1) → Stage (m z)
abbrev Selectors (P : Nat → Suite) (m limit : Nat → Nat) :=
  ∀ z, Dynamic.Picker.Selector (P z) (m z) (limit z)
abbrev Headers (P : Nat → Suite) (m limit q : Nat → Nat) :=
  ∀ z, Tags (P z) (q z) → Dynamic.Picker.Selector (P z) (m z) (limit z)
abbrev States (P : Nat → Suite) (n m limit : Nat → Nat) :=
  fun z ↦ Memory (P z) (n z) (m z) (limit z)
abbrev Windows (m : Nat → Nat) := fun z ↦ Window (m z)

variable {P : Nat → Suite} {m limit u : Nat → Nat}
    (q n : Nat → Nat) (plan : Tables m limit) (sel : Selectors P m limit)
    (tag : Headers P m limit q) (vote : Nat → Bool → Bool)

local notation "B" => bits n
local notation "σ" => States P n m limit

def plain : Meter.Actor.Original P B m σ :=
  fun z ↦ program (n z) (plan z) (sel z) (vote z)

def announced : Meter.Actor.DerivedCode P B m q σ :=
  fun z ids ↦ ⟨program (n z) (plan z) (tag z ids) (vote z), 1⟩

def Fits := ∀ z, Chosen (q z) (plan z)
def Speed (u : Nat → Nat) := ∀ z x, (sel z x).steps ≤ u z
def Time (u : Nat → Nat) := ∀ z t x, (tag z t x).steps ≤ u z

variable (fit : Fits q plan)

include fit

theorem raw_policy (z : Nat) : Policy (choose (plan z) (sel z))
    (originals q (plain n plan sel vote) z) :=
  policy (plan z) (sel z) (vote z) (n z) (fit z)

theorem flex_policy (z : Nat) (t) : Policy (choose (plan z) (tag z t))
    (tagged (announced q n plan tag vote) z t) :=
  policy (plan z) (tag z t) (vote z) (n z) (fit z)

theorem raw_within (speed : Speed sel u) :
    RawPrice q (fun z ↦ price (q z) (u z)) (plain n plan sel vote) :=
  fun z ↦ within _ _ _ _ (fit z) (speed z)

theorem flex_within (speed : Time q tag u) :
    FlexPrice (fun z ↦ price (q z) (u z)) (announced q n plan tag vote) := by
  intro z ids
  refine ⟨?_,within _ _ _ _ (fit z) (speed z ids)⟩
  change 1 ≤ u z + Machine.total (q z) (q z) (q z+1) + 5
  omega

variable (pq : PolyBound q) (pu : PolyBound u)

include pq pu

theorem raw_permission {X : RawPolicy P B m σ} (speed : Speed sel u)
    (permit : X.player (plain n plan sel vote)) :
    RawPolicy.Allowed X q (plain n plan sel vote) :=
  ⟨permit, _, price_poly pq pu, raw_within _ _ _ _ _ fit speed⟩

theorem flex_permission {X : FlexPolicy P B m q σ} (speed : Time q tag u)
    (permit : X.player (announced q n plan tag vote)) :
    FlexPolicy.Allowed X (announced q n plan tag vote) :=
  ⟨permit, _, price_poly pq pu, flex_within _ _ _ _ _ fit speed⟩

end Codes
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster
