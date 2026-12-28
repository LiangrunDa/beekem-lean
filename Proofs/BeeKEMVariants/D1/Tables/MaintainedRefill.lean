module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedCore

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {z : Site M} {a : Item M} {is : List Nat}

open RosterTree.Fast
open D1Pool (entries patch rebuildCode)

variable {u : Restored M}

def refill (before : D1Dirty.Store M) (u : Restored M) : D1Dirty.Store M :=
  let pool := D1Pool.rebuild before.pool (entries u.data.keys)
  let changed := ((D1Dirty.sweep u.live.root).log.emit []).1
  ⟨pool,patch pool before.memory changed,u.live,u.links⟩

def refillFrames (u : Restored M) :=
  let n := u.data.keys.length
  let log := D1Dirty.sweep u.live.root
  let out := log.log.emit []
  n + (1+2*n) + (1+3*n) + log.reads + log.made + out.2 + 3*out.1.length

structure Refilled (before : D1Dirty.Store M) (u : Restored M)
    (h : Variants.C1.History (Fin M)) (t : View) : Prop where
  ready : D1Dirty.Ready (refill before u) h t (max before.pool.h.cap (Roster.roster h t).card)
  budget : refillFrames u = 16*(Roster.roster h t).card + 4
  pool : D1Pool.Runs (rebuildCode (entries u.data.keys)) before.pool (refill before u).pool ()
    (1 + 2*(Roster.roster h t).card) (1 + 3*(Roster.roster h t).card)
  patching :
    let new := refill before u
    let changes := ((D1Dirty.sweep u.live.root).log.emit []).1
    D1Pool.Writes new.pool changes before.memory new.memory
      (2*(Roster.roster h t).card) (Roster.roster h t).card

theorem Good.refill_ok (ok : Good z g s x f)
    (links : Linked u.live u.links h t)
    (next : u.live.tag = z.store.tree.tag + 1) (keys : u.data.keys = rows h t) :
    Refilled z.store u h t := by
  have pool := ok.ready.pool
  have base := pool.past.exact.1
  let p := D1Pool.rebuild z.store.pool (entries u.data.keys)
  have after : D1Pool.Linked p u.live h t
      (max z.store.pool.h.cap (Roster.roster h t).card) := by
    dsimp only [p]
    rw [keys]
    refine ⟨links.tree,?_,?_,D1Pool.rebuild_reads base _ _⟩
    · have past := D1Pool.History.commit pool.past (D1Pool.entries_unique h t)
      rw [D1Pool.entries_length] at past
      rw [length_rows]
      exact past
    rw [D1Pool.rebuild_epoch,pool.synced,next]
  obtain ⟨len,held,writes⟩ := after.rebuild_fields z.store.memory
  have emit : ((D1Pool.Changes.all u.live.root).emit []).2 =
      2*(Roster.roster h t).card + 1 := by
    rw [D1Pool.Changes.emit_spec] at len ⊢
    simp only [List.append_nil] at len
    rw [len]
  constructor
  · refine ⟨after,?_,links⟩
    rw [refill,D1Dirty.sweep_eq]
    exact held
  · simp only [refillFrames,D1Dirty.sweep_eq,keys,links.tree.listed,length_rows,len,emit]
    omega
  · have assign := base.rebuild_cost (D1Pool.entries_unique h t)
    rw [D1Pool.entries_length] at assign
    dsimp only [refill]
    rw [keys]
    exact assign
  · rw [len] at writes
    dsimp only [refill]
    rw [D1Dirty.sweep_eq]
    exact writes

end BeeKEMVariants.Dynamic.Maintained
