module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Programs

open Lottery (RawPolicy FlexPolicy)
open Meter.Actor (RawPrice FlexPrice)

abbrev bits (n : Nat → Nat) := fun z ↦ n z + 1

abbrev States (P : Nat → Suite) (n m : Nat → Nat) :=
  fun z ↦ Machine.State (All.People (m z)) (Response (All.People (m z)) (P z) (n z+1))

variable (P : Nat → Suite) (n m p r : Nat → Nat) (watch : Nat → Watch)
    (vote : Nat → Bool → Bool)

local notation "M" => All.count m
local notation "Q" => Broadcast.Family.budget m p r
local notation "B" => bits n
local notation "σ" => States P n m

def plain : Meter.Actor.Original P B M σ :=
  fun z ↦ Machine.run (P z) (n z) 0 (All.second (m z)) (All.guests (m z))
    (p z) (r z) (watch z) (vote z)

def announced : Meter.Actor.DerivedCode P B M Q σ :=
  fun z ↦ Meter.Actor.fixed (Q z) (plain P n m p r watch vote z)

def charge (m p r : Nat → Nat) := fun z ↦
  Machine.total (m z) (r z) (Broadcast.Family.budget m p r z + 1)

theorem charge_poly {m p r : Nat → Nat} (pm : PolyBound m) (pp : PolyBound p) (pr : PolyBound r) :
    PolyBound (charge m p r) :=
  Machine.total_poly pm pr ((Broadcast.Family.polynomial pm pp pr).add (PolyBound.const 1))

theorem within_plain : RawPrice Q (charge m p r) (plain P n m p r watch vote) := by
  intro z
  have fit := Machine.run_within (P z) (n z) 0 (All.second (m z)) (All.guests (m z))
    (p z) (r z) (watch z) (vote z) le_rfl
  rw [All.size] at fit
  exact fit

theorem within_tagged : FlexPrice (charge m p r) (announced P n m p r watch vote) :=
  fun z ↦ Meter.Actor.fixed_fits (within_plain _ _ _ _ _ _ _ z)

theorem behavior (z : Nat) :
    Policy 0 (p z) (m z) (Meter.Actor.originals Q (plain P n m p r watch vote) z) := by
  have ok := Machine.run_policy (P z) (n z) (p z) (r z) (watch z) (vote z)
    (All.distinct (m z)) le_rfl
  rw [All.size] at ok
  exact ok

theorem behavior_tagged (z : Nat) (tag) :
    Policy 0 (p z) (m z) (Meter.Actor.tagged (announced P n m p r watch vote) z tag) :=
  behavior P n m p r watch vote z

theorem allowed_plain :
    Family.Original (fun _ ↦ 0) p m Q (Meter.Actor.originals Q (plain P n m p r watch vote)) :=
  ⟨Meter.Actor.originals_limit _ _, fun _ ↦ capacity _ _ _, behavior P n m p r watch vote⟩

theorem allowed_tagged :
    Family.Allowed (fun _ ↦ 0) p m (Meter.Actor.tagged (announced P n m p r watch vote)) :=
  ⟨Meter.Actor.tagged_limit _, fun _ ↦ capacity _ _ _, behavior_tagged P n m p r watch vote⟩

variable (pm : PolyBound m) (pp : PolyBound p) (pr : PolyBound r)

include pm pp pr

theorem raw_permits {X : RawPolicy P B M σ} (permit : X.player (plain P n m p r watch vote)) :
    RawPolicy.Allowed X Q (plain P n m p r watch vote) :=
  ⟨permit, _, charge_poly pm pp pr, within_plain _ _ _ _ _ _ _⟩

theorem flex_permits {X : FlexPolicy P B M Q σ}
    (permit : X.player (announced P n m p r watch vote)) :
    FlexPolicy.Allowed X (announced P n m p r watch vote) :=
  ⟨permit, _, charge_poly pm pp pr, within_tagged _ _ _ _ _ _ _⟩

end Programs
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
