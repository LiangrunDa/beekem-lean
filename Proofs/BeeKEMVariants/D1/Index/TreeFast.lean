module

public import Proofs.BeeKEMVariants.D1.Index.TreeChain

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree.Fast

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M : Nat} {g h : Variants.C1.History (Fin M)} {s t : View}
  {a : Item M} {idx : Range.Index} {f : Generation (Key M)}
  {e : Edit M} {next : Table M} {p : Nat}

structure Updated (M : Nat) where
  info : Output M
  links : Table M

def reviseOne (f : Generation (Key M)) (next : Table M) (e : Edit M) : Updated M :=
  let tree := revise f e
  let links := patch f next e
  ⟨{tree with frames := tree.frames + links.2}, links.1⟩

def rebuild (f : Generation (Key M)) (next : Table M) (p : Nat) (e : Edit M) : Updated M :=
  let a := front f next p
  let b := streamEdit e a.1
  let z := build b.1
  let pair := switch f z.1
  let links := Links.wire slot next none b.1
  ⟨⟨pair.1, some pair.2, some b.1, a.2 + b.2 + z.2 + links.2 + 1⟩, links.1⟩

def execute (f : Generation (Key M)) (next : Table M) (idx : Range.Index)
    (old : Fin M → Option Nat) (ds : Fin M → Nat) (a : Item M) : Updated M :=
  let e := plan idx old ds a
  if rebuildFor idx a then rebuild f next a.past e else reviseOne f next e

structure Same (actual : Updated M) (reference : Output M) : Prop where
  live : actual.info.live = reference.live
  returned : actual.info.returned = reference.returned
  emitted : actual.info.emitted = reference.emitted

theorem rebuild_same (before : Linked f next g s) (p : Nat) (e : Edit M) :
    Same (rebuild f next p e) (refresh f p e) := by
  constructor <;> simp only [rebuild, refresh, (front_spec before p).1]

theorem execute_same (before : Linked f next g s) (idx : Range.Index)
    (old : Fin M → Option Nat) (ds : Fin M → Nat) (a : Item M) :
    Same (execute f next idx old ds a) (run f idx old ds a) := by
  cases flag : rebuildFor idx a with
  | true =>
    have ex : exceptional a.event.structural idx.n a.past = true := flag
    simp only [execute, run, changeRoster, flag, ex, ite_true]
    exact rebuild_same before _ _
  | false =>
    have ex : exceptional a.event.structural idx.n a.past = false := flag
    simp only [execute, run, changeRoster, flag, ex, Bool.false_eq_true, ite_false]
    exact ⟨rfl, rfl, rfl⟩

theorem rebuild_bound (before : Linked f next g s)
    (emit : (rebuild f next p e).info.emitted = some (rows h t)) :
    Path (rebuild f next p e).links (rows h t) ∧
      (rebuild f next p e).info.frames ≤ 6 * (Roster.roster h t).card + 8 := by
  let a := front f next p
  let b := streamEdit e a.1
  have eq : b.1 = rows h t := Option.some.inj emit
  have input : a.2 = a.1.length + 1 := (front_spec before p).2
  have edit : b.1 = e.apply a.1 ∧ b.2 ≤ a.1.length + 1 := stream_spec e a.1
  have len := (e.length a.1).1
  rw [← edit.1, eq, length_rows] at len
  constructor
  · change Path (Links.wire slot next none b.1).1 (rows h t)
    rw [eq]
    exact Links.wire_path (unique h t) next
  · change a.2 + b.2 + (build b.1).2 + (Links.wire slot next none b.1).2 + 1 ≤ _
    rw [(build_spec _).2.2.2, (Links.wire_bound ..).1, eq, length_rows]
    omega

def budget (oldCount newCount : Nat) (extra : Bool) : Nat :=
  if extra then 6 * newCount + 8 else 2 * levels oldCount + 3

theorem execute_spec (before : Linked f next g s)
    (rep : Range.Index.Represents g.dag g.event s idx) (result : Result g s idx a h t) :
    let out := execute f next idx (binding g s) (drops g s) a
    Linked out.info.live out.links h t ∧
      out.info.frames ≤ budget (Roster.roster g s).card (Roster.roster h t).card
        (rebuildFor idx a) := by
  obtain ⟨tr, tree, _⟩ := run_spec before.tree rep result
  have same := execute_same before idx (binding g s) (drops g s) a
  have after : Matches (execute f next idx (binding g s) (drops g s) a).info.live h t :=
    same.live.symm ▸ tree
  refine ⟨⟨after, ?_⟩, ?_⟩
  · cases flag : rebuildFor idx a with
    | true =>
      have emit := same.emitted.trans (tr.extra flag).2.2
      simp only [execute, flag, ite_true] at emit ⊢
      exact (rebuild_bound before emit).1
    | false =>
      have full : kept idx (rows g s) a = (rows g s, 0) := by
        rw [kept, cut]
        exact ite_eq_right (Bool.eq_false_iff.mp flag)
      have eq := result.keys
      rw [step, full] at eq
      simp only [execute, flag, Bool.false_eq_true, ite_false]
      exact patch_path before (compatible ..) eq
  · cases flag : rebuildFor idx a with
    | true =>
      have emit := same.emitted.trans (tr.extra flag).2.2
      simp only [execute, flag, ite_true] at emit ⊢
      exact (rebuild_bound before emit).2
    | false =>
      have treeCost := tr.cost
      have extra := patch_cost before.tree next (plan idx (binding g s) (drops g s) a)
      have ex : exceptional a.event.structural idx.n a.past = false := flag
      simp only [run, changeRoster, ex, flag, Bool.false_eq_true, ite_false,
        RosterTree.budget] at treeCost
      simp only [execute, flag, Bool.false_eq_true, ite_false, reviseOne, budget, ← before.tree.count]
      omega

theorem execute_local {ev : Variants.C1.Event (Fin M)}
    (before : Linked f next g (g.inbox ev.author))
    (rep : Range.Index.Represents g.dag g.event (g.inbox ev.author) idx) :
    let w := g.inbox ev.author
    let out := execute f next idx (binding g w) (drops g w) (localItem g ev)
    Linked out.info.live out.links (g.publish ev) (Roster.post g ev) ∧
      out.info.frames ≤ 2 * levels (Roster.roster g w).card + 3 := by
  have normal : rebuildFor idx (localItem g ev) = false := by
    simp [rebuildFor, exceptional, localItem, item, rep.count]
  have h := execute_spec before rep (issue rep)
  rw [normal] at h
  exact h

end BeeKEMVariants.Dynamic.RosterTree.Fast
