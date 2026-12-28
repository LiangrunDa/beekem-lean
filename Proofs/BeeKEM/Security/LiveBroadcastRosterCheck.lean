module

public import Proofs.BeeKEM.Security.LiveBroadcastRosterCodes

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Codes

open Common.Route (Tags fromInitial fromHeader)
open Common.Route.Meter

variable {P : Nat → Suite} {m limit u : Nat → Nat}
    (q h : Nat → Nat) (plan : Tables m limit) (sel : Selectors P m limit)
    (tag : Headers P m limit q) (a : ∀ z, User (m z))

def series (m q : Nat → Nat) : Designs (Windows m) m q (fun _ ↦ 1) (fun _ ↦ 1) :=
  fun z k ↦ Window.design (q z) k

def list (m q : Nat → Nat) : Menus (Windows m) m q (fun _ ↦ 1) :=
  fun z _ i ↦ menu i.founder i.early i.more (q z)

def build (m q : Nat → Nat) : Builders (list m q) :=
  fun _ _ i ↦ source i.founder i.early i.more _

def check (m q : Nat → Nat) : Implement (series m q) :=
  search (build m q) (unlimited (Windows m) m)

theorem built (m q : Nat → Nat) : Bounded (check m q) (CommonRound.Family.cost m q) :=
  Common.Route.Meter.bounded (build m q) (unlimited (Windows m) m)
    (b := CommonRound.Family.buildCost m q) (p := fun _ ↦ 1)
    (fun _ _ _ _ ↦ source_within _ _ _ _)
    (fun _ _ _ _ ↦ Common.Compile.AccessCode.unrestricted_within)

def leader (z : Nat) (ids : Tags (P z) (q z)) :=
  (choose (plan z) (tag z ids) (fun _ ↦ ids 0)).founder

def rawPick : Originals P (Windows m) m q h (fun _ ↦ 1) :=
  fun z _ _ ↦ fromInitial (mark (a z)) (choose (plan z) (sel z))

def flexPick : Tagged P (Windows m) m q h (fun _ ↦ 1) :=
  fun z _ _ ↦ fromHeader (fun ids ↦ mark (leader q plan tag z ids))
    (fun ids ↦ choose (plan z) (tag z ids))

def inspect (z : Nat) (pk : Common.Route.Initial (P z) (m z)) : Cost.Tick (Window (m z)) :=
  ⟨choose (plan z) (sel z) pk, (sel z pk).steps + 5⟩

def inspectBoth (z : Nat) (ids : Tags (P z) (q z))
    (pk : Common.Route.Initial (P z) (m z)) : Cost.Tick (Window (m z)) :=
  ⟨choose (plan z) (tag z ids) pk, (tag z ids pk).steps + 5⟩

def flags (z : Nat) (ids : Tags (P z) (q z)) : Cost.Tick (User (m z) → Bool) :=
  ⟨mark (leader q plan tag z ids), (tag z ids (fun _ ↦ ids 0)).steps + 6⟩

def rawCode : Choose (rawPick q h plan sel a) :=
  fun z _ _ ↦ byInitial (mark (a z)) (inspect plan sel z) (fun _ ↦ rfl)

def flexCode : ChooseTag (flexPick q h plan tag) :=
  fun z _ _ ↦ byHeader (flags q plan tag z) (inspectBoth q plan tag z)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)

theorem raw_time (fit : Speed sel u) :
    RawTime (rawCode q h plan sel a) (fun z ↦ firstPrice (m z) (u z + 5)) :=
  fun z _ _ _ ↦ byInitial_price (mark (a z)) (inspect plan sel z) (fun _ ↦ rfl)
    (fun x ↦ Nat.add_le_add_right (fit z x) 5)

theorem flex_time (fit : Time q tag u) :
    FlexTime (flexCode q h plan tag) (fun z ↦ headerPrice (q z) (m z) (u z+6) (u z+5)) :=
  fun z _ _ _ ↦ byHeader_price (flags q plan tag z) (inspectBoth q plan tag z)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun ids ↦ Nat.add_le_add_right (fit z ids (fun _ ↦ ids 0)) 6)
    (fun ids x ↦ Nat.add_le_add_right (fit z ids x) 5)

variable (pm : PolyBound m) (pq : PolyBound q) (pu : PolyBound u)

include pm pq pu

theorem raw_ready (fit : Speed sel u) : RawReady (check m q) (rawCode q h plan sel a) :=
  ⟨(PolyBound.const 1).clog_two, ⟨_, CommonRound.Family.cost_poly pm pq, built m q⟩,
    ⟨_, first_poly pm (pu.add (PolyBound.const 5)), raw_time _ _ _ _ _ fit⟩⟩

theorem flex_ready (fit : Time q tag u) : FlexReady (check m q) (flexCode q h plan tag) :=
  ⟨(PolyBound.const 1).clog_two, ⟨_, CommonRound.Family.cost_poly pm pq, built m q⟩,
    ⟨_, header_poly pq pm (pu.add (PolyBound.const 6)) (pu.add (PolyBound.const 5)),
      flex_time _ _ _ _ fit⟩⟩

end Codes
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster
