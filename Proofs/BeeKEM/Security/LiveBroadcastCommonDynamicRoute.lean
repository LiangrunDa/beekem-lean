module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicCodes
public import Proofs.BeeKEM.Security.CommonCostRouteHeader

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Codes

open Common.Route (fromInitial fromHeader)
open Common.Route.Meter

def mark {m : Nat} (u : User m) := decide (some u ≠ some (0 : User m))

variable {P : Nat → Suite} {m limit r : Nat → Nat}
    (sel : Initial P m limit) (tag : NamedTags P m limit r)
local notation "M" => All.count m
local notation "Q" => Broadcast.Family.budget m limit r
local notation "V" => Family.engine (m := All.count m) (fun _ ↦ 0) m limit (Broadcast.Family.budget m limit r)
local notation "J" => Family.series (m := All.count m) (fun _ ↦ 0) m limit (Broadcast.Family.budget m limit r)

def plainPick (h : Nat → Nat) : Originals P (Family.Choices limit) M Q h (fun _ ↦ 1) :=
  fun z _ _ ↦ fromInitial mark (Picker.choice (sel z))

def tagPick (h : Nat → Nat) : Tagged P (Family.Choices limit) M Q h (fun _ ↦ 1) :=
  fun z _ _ ↦ fromHeader (fun _ ↦ mark) (fun ids ↦ Picker.choice (tag z ids))

def rawCode (h : Nat → Nat) : Choose (plainPick (r := r) sel h) :=
  fun z _ _ ↦ byInitial mark (sel z) (fun _ ↦ rfl)

def flexCode (h : Nat → Nat) : ChooseTag (tagPick tag h) :=
  fun z _ _ ↦ byHeader (fun _ ↦ ⟨mark,1⟩) (tag z) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

variable (h : Nat → Nat) {u : Nat → Nat}

theorem raw_time (fit : Speed P m limit sel u) :
    RawTime (rawCode (r := r) sel h) (fun z ↦ firstPrice (M z) (u z)) :=
  fun z _ _ _ ↦ byInitial_price mark (sel z) (fun _ ↦ rfl) (fit z)

theorem flex_time (fit : TagSpeed P m limit r tag u) :
    FlexTime (flexCode tag h) (fun z ↦ headerPrice (Q z) (M z) 1 (u z)) :=
  fun z _ _ _ ↦ byHeader_price (fun _ ↦ ⟨mark,1⟩) (tag z) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ le_rfl) (fit z)

variable (pm : PolyBound m) (pl : PolyBound limit) (pr : PolyBound r) (pu : PolyBound u)

include pm pl pr pu

theorem raw_ready (fit : Speed P m limit sel u) : RawReady V (rawCode sel h) :=
  Family.raw_ready _ _ _ (pm.add (PolyBound.const 1)) (Broadcast.Family.polynomial pm pl pr)
    (first_poly (pm.add (PolyBound.const 1)) pu) (raw_time sel h fit)

theorem flex_ready (fit : TagSpeed P m limit r tag u) : FlexReady V (flexCode tag h) :=
  Family.flex_ready _ _ _ (pm.add (PolyBound.const 1)) (Broadcast.Family.polynomial pm pl pr)
    (header_poly (Broadcast.Family.polynomial pm pl pr) (pm.add (PolyBound.const 1))
      (PolyBound.const 1) pu) (flex_time tag h fit)

end Codes
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
