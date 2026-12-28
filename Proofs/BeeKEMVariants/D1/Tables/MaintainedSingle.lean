module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedCore

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {z : Site M} {a : Item M} {is : List Nat}

def Site.single (z : Site M) (x : Fin M) (a : Item M) : Site M :=
  ⟨D1Dirty.advance z.store z.source.index z.source.count a, z.source.move x a,z.marks⟩

def Site.make (z : Site M) (e : Variants.C1.Event (Fin M)) (slot : Nat) : Item M :=
  ⟨e,slot,z.source.index.n,z.source.count e.author,z.source.self⟩

theorem Good.make (ok : Good z g (g.inbox e.author) e.author f) :
    z.make e (f g.rank) = CatchUp.moveItem f (localItem g e) := by
  rw [Site.make,ok.index.count,ok.count,ok.self]
  rfl

theorem Good.single (ok : Good z g s x f)
    (result : HotRoster.Result g s z.source.index a h t)
    (tag : shift z.source.index a x (Threshold.tau g.dag g.event s x) =
      Threshold.tau h.dag h.event t x) :
    let next := z.single x (CatchUp.moveItem f a)
    Good next h t x f ∧ next.capacity = max z.capacity (Roster.roster h t).card := by
  let next := z.single x (CatchUp.moveItem f a)
  have ready : D1Dirty.Ready next.store h t (max z.capacity (Roster.roster h t).card) := by
    change D1Dirty.Ready (D1Dirty.advance z.store z.source.index z.source.count a) _ _ _
    rw [ok.count]
    exact ok.ready.advance_ok ok.index result
  have source : next.source =
      CatchUp.moveSource f (CatchUp.Source.load h t (advance z.source.index a) x) := by
    change z.source.move x (CatchUp.moveItem f a) = _
    conv => lhs; rw [ok.source_eq]
    rw [CatchUp.move_source,CatchUp.move_eq]
    simp only [CatchUp.Source.load,result.count,result.addr,tag]
  change Good next _ _ _ _ ∧ next.capacity = _
  have cap : next.capacity = _ := ready.capacity
  refine ⟨⟨by rw [cap]; exact ready,?_,?_,?_,?_⟩,cap⟩
  · rw [source]; exact result.index
  all_goals rw [source]; rfl

theorem Good.issue (ok : Good z g (g.inbox e.author) e.author f) :
    let w := g.publish e
    let next := z.single e.author (z.make e (f g.rank))
    Good next w (w.inbox e.author) e.author f ∧
      next.capacity = max z.capacity (Roster.roster w (w.inbox e.author)).card := by
  rw [ok.make]
  dsimp only
  rw [← History.publish_slice]
  exact ok.single (HotRoster.issue ok.index) (shift_issue ok.index)

theorem Good.receive (ok : Good z g (g.inbox x) x f)
    (known : i ∈ g.seen) (fresh : i ∉ g.inbox x) (ready : g.dag.past i ⊆ g.inbox x) :
    let w := g.receive x i
    let next := z.single x (CatchUp.moveItem f (incoming g i))
    Good next w (w.inbox x) x f ∧
      next.capacity = max z.capacity (Roster.roster w (w.inbox x)).card := by
  apply ok.single (HotRoster.receive ok.index known fresh ready)
  rw [receive_view known ready]
  exact shift_value ok.index (g.localClosed x) fresh ready x

end BeeKEMVariants.Dynamic.Maintained
