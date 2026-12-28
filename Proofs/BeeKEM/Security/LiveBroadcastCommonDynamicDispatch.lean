module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicBias
public import Proofs.BeeKEM.Security.CommonCostRouteDispatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Codes

open Common.Route.Meter (Dispatch)
variable {m limit r s : Nat → Nat}

local notation "M" => All.count m
local notation "Q" => Broadcast.Family.budget m limit r

abbrev Tests (m limit : Nat → Nat) :=
  ∀ z, Dispatch (User (All.count m z)) (Fin (limit z + 1))

abbrev Both (m limit r : Nat → Nat) :=
  ∀ z, Dispatch (Wide.Slot (Broadcast.Family.budget m limit r z) ⊕ User (All.count m z))
    (Fin (limit z + 1))

variable (P : Nat → Suite) (tests : Tests m limit) (both : Both m limit r)

def usingKeys : Initial P m limit := fun z x ↦ Dispatch.step x (tests z)

def usingBoth : NamedTags P m limit r :=
  fun z ids x ↦ Dispatch.step (Sum.elim ids x) (both z)

theorem keys_value (z : Nat) (x : User (M z) → (P z).PK) :
    Picker.choice (usingKeys P tests z) x = Dispatch.value x (tests z) :=
  Dispatch.step_value _ _

theorem both_value (z : Nat) (ids : Wide.Slot (Q z) → (P z).PK) (x : User (M z) → (P z).PK) :
    Picker.choice (usingBoth P both z ids) x = Dispatch.value (Sum.elim ids x) (both z) :=
  Dispatch.step_value _ _

theorem keys_price (bound : ∀ z, (tests z).nodes ≤ s z) :
    Speed P m limit (usingKeys P tests) (fun z ↦ 6 * s z) :=
  fun z x ↦ Dispatch.within x (bound z)

theorem both_price (bound : ∀ z, (both z).nodes ≤ s z) :
    TagSpeed P m limit r (usingBoth P both) (fun z ↦ 6 * s z) :=
  fun z ids x ↦ Dispatch.within (Sum.elim ids x) (bound z)

end Codes
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
