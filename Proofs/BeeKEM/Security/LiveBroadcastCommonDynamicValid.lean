module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicRoute
public import Proofs.BeeKEM.Security.CommonRouteFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Codes

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open Meter.Actor (originals tagged)
open Programs (bits)
open Common.Route (Routes RawMatch FlexMatch Valid Complete)
variable {P : Nat → Suite} {n m limit r h : Nat → Nat}

local notation "M" => All.count m
local notation "Q" => Broadcast.Family.budget m limit r
local notation "B" => bits n
local notation "σ" => States P n m limit
local notation "V" => Family.engine (m := All.count m) (fun _ ↦ 0) m limit (Broadcast.Family.budget m limit r)
local notation "J" => Family.series (m := All.count m) (fun _ ↦ 0) m limit (Broadcast.Family.budget m limit r)

variable (sel : Initial P m limit) (tag : NamedTags P m limit r)
    (watch : Watches limit) (vote : Nat → Bool → Bool)
local notation "A" => originals Q (plain P n m limit r sel watch vote)
local notation "B'" => tagged (announced P n m limit r tag watch vote)

def rawPath (h : Nat → Nat) : Routes P (Family.Choices limit) M Q h :=
  fun z _ ↦ Common.Route.initial (Picker.choice (sel z))

def flexPath (h : Nat → Nat) : Routes P (Family.Choices limit) M Q h :=
  fun z _ ↦ Common.Route.header (fun ids ↦ Picker.choice (tag z ids))

variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (n z+1))

theorem raw_match (z k : Nat) (_ : 1 ≤ k) (i : Fin 1) :
    RawMatch (rawPath (r := r) sel h z k) (Common.Route.branch (J z k) i)
      (K z) (plainPick sel h z k i) :=
  Common.Route.initial_match _ _ mark _ (fun _ ↦ rfl)

theorem flex_match (z k : Nat) (_ : 1 ≤ k) (i : Fin 1) :
    FlexMatch (flexPath tag h z k) (Common.Route.branch (J z k) i)
      (K z) (tagPick tag h z k i) :=
  Common.Route.header_match _ _ (fun _ ↦ mark) _ (fun _ _ ↦ rfl)

variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

theorem raw_valid (h : Nat → Nat) :
    Valid (rawPath sel h) J S (fun z _ ↦ A z) :=
  fun _ _ _ ↦ ⟨fun _ ↦ Common.Route.initial_stable _ _,
    ae_of_all _ fun _ ↦ ⟨_, Dynamic.sound _ _ _ _ _, Public.Reads.all _⟩⟩

theorem flex_valid (h : Nat → Nat) : Valid (flexPath tag h) J S B' :=
  fun _ _ _ ↦ ⟨fun _ ↦ Common.Route.header_stable _ _,
    ae_of_all _ fun _ ↦ ⟨_, Dynamic.sound _ _ _ _ _, Public.Reads.all _⟩⟩

theorem raw_complete :
    Complete (rawPath sel h) J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) :=
  fun z k _ ↦ full_original (hh z) (K z) (e z) (S z) (capacity _ _ _)
    (behavior _ _ _ _ _ _ _ _ z) k

theorem flex_complete (f : ∀ z, Transform (Draw (P z) (M z) (Q z) (h z)) (B z)) :
    Complete (flexPath tag h) J hh K e S f B' :=
  fun z k _ ↦ full (hh z) (K z) (e z) (f z) (S z)
    (behavior_tagged _ _ _ _ _ _ _ _ z) (capacity _ _ _) k

end Codes
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
