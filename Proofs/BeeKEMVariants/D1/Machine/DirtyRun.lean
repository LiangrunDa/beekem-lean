module

public import Proofs.BeeKEMVariants.D1.Machine.DirtyAccess

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Dirty

open D1Pool (Changes Delta row layout)
open HotRoster (Key)
open Std.DTreeMap.Internal

variable {M n a b c : ℕ}

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster
open D1Pool (Table Linked Memory Holds Runs Written)

structure Store (M : ℕ) where
  pool : Table M
  memory : Memory M
  tree : RosterTree.Generation (Key M)
  chain : RosterTree.Fast.Table M

structure Ready (z : Store M) (g : Variants.C1.History (Fin M)) (s : View) (peak : ℕ) : Prop where
  pool : Linked z.pool z.tree g s peak
  fields : Holds z.pool z.memory z.tree.root
  chain : RosterTree.Fast.Linked z.tree z.chain g s

def writeBack (z : Store M) (e : Edit M) (u : Update M) : Store M :=
  let p := D1Pool.take z.pool e u.emitted
  let changed := (u.part.log.emit []).1
  ⟨p,D1Pool.patch p z.memory changed,u.live,u.links⟩

def advance (z : Store M) (idx : Range.Index) (ds : Fin M → ℕ) (a : Item M) : Store M :=
  let e := edit z.pool idx ds a
  let u := execute z.tree z.chain e (RosterTree.rebuildFor idx a) a.past
  writeBack z e u

variable {z : Store M} {peak : ℕ} {idx : Range.Index} {a : Item M}
  {g h : Variants.C1.History (Fin M)} {s t : View}

theorem Ready.advance_ok (before : Ready z g s peak)
    (rep : Range.Index.Represents g.dag g.event s idx)
    (result : HotRoster.Result g s idx a h t) :
    Ready (advance z idx (drops g s) a) h t (max peak (Roster.roster h t).card) := by
  have done := (step before.pool before.fields before.chain rep result).2.2
  exact ⟨done.pool,done.write.nodes,done.online⟩

theorem Ready.capacity (before : Ready z g s peak) : z.pool.h.cap = peak :=
  before.pool.capacity

theorem Ready.current (before : Ready z g s peak) (x : Fin M) :
    D1Pool.active z.pool (HotRoster.last g s) x = Roster.address g s x :=
  before.pool.active_eq x

def io (u : Update M) (now : ℕ) (extra : Bool) : ℕ × ℕ :=
  let out := u.part.log.emit []
  let len := out.1.length
  (3 + D1Pool.reads now extra + 5*u.part.reads + out.2 + 3*len +
    (if extra then 2*now else 0),
   D1Pool.writes now extra + 2*u.part.made + 2*len + (if extra then now else 0))

theorem Ready.budget (before : Ready z g s peak)
    (rep : Range.Index.Represents g.dag g.event s idx)
    (result : HotRoster.Result g s idx a h t) :
    let u := actual z.pool z.tree z.chain idx (drops g s) a
    let extra := RosterTree.rebuildFor idx a
    let prev := (Roster.roster g s).card
    let now := (Roster.roster h t).card
    let L := RosterTree.levels prev
    u.aux ≤ RosterTree.Fast.budget prev now extra ∧
      (io u now extra).1 ≤ (if extra then 10 + 29 * now else 6 + 90 * L) ∧
      (io u now extra).2 ≤ (if extra then 1 + 8 * now else 3 + 12 * L) := by
  have done := (step before.pool before.fields before.chain rep result).2.2
  have emit := done.write.steps
  have size := done.write.size
  obtain ⟨aux,made,opened⟩ := done.prices
  refine ⟨aux,?_⟩
  cases extra : RosterTree.rebuildFor idx a <;>
    simp only [extra,D1Pool.fieldBudget,readLimit,io,D1Pool.reads,D1Pool.writes,
      Bool.false_eq_true,ite_false,ite_true] at emit size made opened ⊢ <;> omega

theorem Ready.issue {event : Variants.C1.Event (Fin M)}
    (before : Ready z g (g.inbox event.author) peak)
    (rep : Range.Index.Represents g.dag g.event (g.inbox event.author) idx) :
    let site := g.inbox event.author
    let out := actual z.pool z.tree z.chain idx (drops g site) (localItem g event)
    let L := RosterTree.levels (Roster.roster g site).card
    let now := (Roster.roster (g.publish event) (Roster.post g event)).card
    Ready (advance z idx (drops g site) (localItem g event))
      (g.publish event) (Roster.post g event) (max peak now) ∧
      out.aux ≤ 2*L+3 ∧ (io out now false).1 ≤ 6+90*L ∧
      (io out now false).2 ≤ 3+12*L := by
  have result := HotRoster.issue rep
  have normal : RosterTree.rebuildFor idx (localItem g event) = false := by
    simp [RosterTree.rebuildFor,RosterTree.exceptional,localItem,item,rep.count]
  have charge := before.budget rep result
  rw [normal] at charge
  exact ⟨before.advance_ok rep result,charge⟩

theorem Ready.arrive {i : ℕ} (before : Ready z g s peak)
    (rep : Range.Index.Represents g.dag g.event s idx)
    (sub : s ⊆ g.seen) (closed : g.dag.Closed s) (known : i ∈ g.seen)
    (fresh : i ∉ s) (past : g.dag.past i ⊆ s) :
    Ready (advance z idx (drops g s) (incoming g i))
      g (Insert.insert i s) (max peak (Roster.roster g (Insert.insert i s)).card) :=
  before.advance_ok rep (HotRoster.arrival rep sub closed known fresh past)

theorem Ready.rebuild {i : ℕ} (before : Ready z g s peak)
    (rep : Range.Index.Represents g.dag g.event s idx)
    (sub : s ⊆ g.seen) (closed : g.dag.Closed s) (known : i ∈ g.seen)
    (fresh : i ∉ s) (past : g.dag.past i ⊆ s)
    (ex : RosterTree.rebuildFor idx (incoming g i) = true) :
    let out := actual z.pool z.tree z.chain idx (drops g s) (incoming g i)
    let now := (Roster.roster g (Insert.insert i s)).card
    out.aux ≤ 6*now+8 ∧ (io out now true).1 ≤ 10+29*now ∧
      (io out now true).2 ≤ 1+8*now := by
  have charge := before.budget rep (HotRoster.arrival rep sub closed known fresh past)
  rw [ex] at charge
  exact charge

def seed (xs : List (Key M)) (m : Memory M) (next : RosterTree.Fast.Table M) : Store M :=
  let f := (RosterTree.build xs).1
  let p := D1Pool.rebuild D1Pool.empty (D1Pool.entries xs)
  let d := (sweep f).log
  ⟨p,D1Pool.patch p m (d.emit []).1,⟨1,f⟩,
    (RosterTree.Links.wire RosterTree.Fast.slot next none xs).1⟩

theorem seed_ready (g : Variants.C1.History (Fin M)) (s : View)
    (m : Memory M) (next : RosterTree.Fast.Table M) :
    Ready (seed (rows g s) m next) g s (Roster.roster g s).card := by
  obtain ⟨linked,chain,_,w⟩ := D1Pool.seed g s m next
  rw [seed]
  dsimp only
  rw [sweep_eq]
  exact ⟨linked,w.nodes,chain⟩

end BeeKEMVariants.Dynamic.D1Dirty
