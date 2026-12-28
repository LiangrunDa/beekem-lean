module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicFull
public import Proofs.BeeKEM.Security.CommonCostRouteMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Family

open Common.Route.Meter

abbrev Choices (limit : Nat → Nat) := fun z ↦ Fin (limit z + 1)

variable {m q h r : Nat → Nat} {P : Nat → Suite}
    (a : ∀ z, User (m z)) (more limit : Nat → Nat)

def menus (q : Nat → Nat) : Menus (Choices limit) m q (fun _ ↦ 1) :=
  fun z _ j ↦ CommonRound.menu (a z) j.val (more z) (q z)

def builders (q : Nat → Nat) : Builders (menus a more limit q) :=
  fun z _ j ↦ CommonRound.source (a z) j.val (more z) (q z)

theorem build (q : Nat → Nat) :
    BuildTime (builders a more limit q) (CommonRound.Family.buildCost m q) :=
  fun z _ _ j ↦ CommonRound.source_within (a z) j.val (more z) (q z)

def series (q : Nat → Nat) : Designs (Choices limit) m q (fun _ ↦ 1) (fun _ ↦ 1) :=
  fun z k j ↦ Dynamic.design (a z) (more z) (q z) k j

def engine (q : Nat → Nat) : Implement (series a more limit q) :=
  search (builders a more limit q) (unlimited (Choices limit) m)

theorem bounded (q : Nat → Nat) :
    Bounded (engine a more limit q) (CommonRound.Family.cost m q) :=
  Common.Route.Meter.bounded (builders a more limit q) (unlimited (Choices limit) m)
    (build a more limit q)
    (p := fun _ ↦ 1) (fun _ _ _ _ ↦ Common.Compile.AccessCode.unrestricted_within)

theorem raw_ready {pick : Originals P (Choices limit) m q h (fun _ ↦ 1)} {U : Choose pick}
    (pm : PolyBound m) (pq : PolyBound q) (pr : PolyBound r) (route : RawTime U r) :
    RawReady (engine a more limit q) U :=
  ⟨(PolyBound.const 1).clog_two,
    ⟨_, CommonRound.Family.cost_poly pm pq, bounded a more limit q⟩, ⟨_, pr, route⟩⟩

theorem flex_ready {tag : Tagged P (Choices limit) m q h (fun _ ↦ 1)} {T : ChooseTag tag}
    (pm : PolyBound m) (pq : PolyBound q) (pr : PolyBound r) (route : FlexTime T r) :
    FlexReady (engine a more limit q) T :=
  ⟨(PolyBound.const 1).clog_two,
    ⟨_, CommonRound.Family.cost_poly pm pq, bounded a more limit q⟩, ⟨_, pr, route⟩⟩

end Family
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
