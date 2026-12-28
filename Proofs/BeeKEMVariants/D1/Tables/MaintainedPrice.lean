module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedSingle

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {z : Site M} {a : Item M} {is : List Nat}

open Range.Program

def Site.effect (z : Site M) (a : Item M) :=
  D1Dirty.actual z.store.pool z.store.tree z.store.chain z.source.index z.source.count a

def singleFrames (z : Site M) (a : Item M) :=
  let u := z.effect a
  let io := D1Dirty.io u u.live.root.size (RosterTree.rebuildFor z.source.index a)
  u.aux + io.1 + io.2 + probe.steps z.source.index a.tag +
    eventSteps z.source.index a.event.structural a.past

def ceiling (old now : Nat) (fork : Bool) :=
  if fork then 43*now + 820 else 104*RosterTree.levels old + 813

theorem Good.single_charge (ok : Good z g s x f)
    (result : HotRoster.Result g s z.source.index a h t) :
    singleFrames z (CatchUp.moveItem f a) ≤
      ceiling (Roster.roster g s).card (Roster.roster h t).card
        (RosterTree.rebuildFor z.source.index a) := by
  have ready := ok.ready.advance_ok ok.index result
  have size := ready.chain.tree.count
  change (D1Dirty.actual z.store.pool z.store.tree z.store.chain z.source.index
    (drops g s) a).live.root.size = _ at size
  have charge := ok.ready.budget ok.index result
  have p := probe_cost z.source.index a.tag
  have q := event_cost z.source.index a.event.structural a.past
  change singleFrames z a ≤ _
  dsimp only [singleFrames,Site.effect]
  rw [ok.count,size]
  obtain ⟨aux,read,write⟩ := charge
  cases test : RosterTree.rebuildFor z.source.index a <;>
    simp only [test,ceiling,RosterTree.Fast.budget,Bool.false_eq_true,ite_false,ite_true] at aux read write ⊢ <;> omega

theorem Good.issue_charge (ok : Good z g (g.inbox e.author) e.author f) :
    RosterTree.rebuildFor z.source.index (z.make e (f g.rank)) = false ∧
    singleFrames z (z.make e (f g.rank)) ≤
      104*RosterTree.levels (Roster.roster g (g.inbox e.author)).card + 813 := by
  have normal : RosterTree.rebuildFor z.source.index (localItem g e) = false := by
    simp [RosterTree.rebuildFor,RosterTree.exceptional,localItem,item,ok.index.count]
  have charge := ok.single_charge (HotRoster.issue ok.index)
  rw [normal] at charge
  rw [ok.make]
  exact ⟨normal,charge⟩

def splitAtEvent (g : Variants.C1.History (Fin M)) (s : View) (i : Nat) : Bool :=
  (g.event i).structural &&
    decide (Threshold.size g.event (g.dag.past i) < Threshold.size g.event s)

theorem Good.arrival_charge (ok : Good z g (g.inbox x) x f)
    (known : i ∈ g.seen) (fresh : i ∉ g.inbox x) (ready : g.dag.past i ⊆ g.inbox x) :
    let a := CatchUp.moveItem f (incoming g i)
    let now := (Roster.roster g ((g.receive x i).inbox x)).card
    RosterTree.rebuildFor z.source.index a = splitAtEvent g (g.inbox x) i ∧
      singleFrames z a ≤ ceiling (Roster.roster g (g.inbox x)).card now
        (splitAtEvent g (g.inbox x) i) := by
  have flag : RosterTree.rebuildFor z.source.index (incoming g i) =
      splitAtEvent g (g.inbox x) i := by
    rw [RosterTree.rebuildFor,RosterTree.exceptional,ok.index.count]
    rfl
  have cost := ok.single_charge (HotRoster.receive ok.index known fresh ready)
  rw [flag] at cost
  exact ⟨flag,cost⟩

end BeeKEMVariants.Dynamic.Maintained
