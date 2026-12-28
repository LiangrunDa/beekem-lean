module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedAfter
public import Proofs.BeeKEMVariants.D1.Tables.MaintainedTip

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {Q : Nat} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {φ : Slots M} {tape : Fin Q → Input M} {w : Network M} {msg : Input M}
    {n : Nat} {q : Fin Q}

variable {r : Request (Fin M)} {u a : Fin M} {j : Nat}

open Head.LocalName

inductive Work (M : Nat) where
  | revise (prior : Name (Fin M)) (target : Option Nat)
  | rebuild (xs : List Nat)

def consult : Variants.C1.Event (Fin M) → Option (Fin M)
  | .update x | .remove _ x => some x
  | _ => none

def oldSlot (g : Variants.C1.History (Fin M)) (e : Variants.C1.Event (Fin M)) :=
  (consult e).bind (Roster.address g (g.inbox e.author))

def prepare (prior : Option (Name (Fin M))) (before after : Site M)
    (e : Variants.C1.Event (Fin M)) : Work M × Nat :=
  match prior with
  | some id =>
    (.revise id ((consult e).bind before.current),if (consult e).isSome then 3 else 0)
  | none => (.rebuild after.snapshot.1,after.snapshot.2)

def change (locate : Nat → Nat) (ref : Option Nat) :
    Variants.C1.Event (Fin M) → Stage.Change
  | .grant .. => .keep
  | .join _ => .grow
  | .update _ => .replace (locate (ref.getD 0))
  | .remove .. => ref.elim .keep fun j ↦ .shrink (locate j)

theorem change_eq (v : Stage.Version Q M) (e : Variants.C1.Event (Fin M)) :
    change (Stage.find v) (oldSlot g e) e = Stage.action g v e := by
  cases e <;> rfl

theorem Good.prepared {z : Site M} (valid : Good z g (g.inbox e.author) e.author f)
    (id : Name (Fin M)) (after : Site M) :
    let use := prepare (some id) z after e
    use.1 = Work.revise id ((oldSlot g e).map f) ∧ use.2 ≤ 3 := by
  dsimp only [prepare,oldSlot]
  cases test : consult e with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some x =>
    rw [Option.bind_some,Option.bind_some,valid.current]
    exact ⟨rfl,le_rfl⟩

def Local.publication (l : Local M) (prior : Option (Name (Fin M)))
    (e : Variants.C1.Event (Fin M)) (slot : Nat) :=
  let before := l.sites e.author
  let after := before.single e.author (before.make e slot)
  prepare prior before after e

def pubBound (g : Variants.C1.History (Fin M)) (e : Variants.C1.Event (Fin M))
    (head : Option (Name (Fin M))) :=
  104 * RosterTree.levels (people g e.author) + 813 +
    if head.isSome then 3 else 4*people (g.publish e) e.author + 3

variable {l : Local M}

theorem Exact.publication (ok : Exact tr l φ q.val)
    (hit : (tr.idx q).plan (tr.cmd q) = .publish e) :
    let st := (tr.idx q).state
    let g := st.hist
    let db := (tr.idx q).book
    let k := φ e.author g.rank
    let msg := Input.publish e k
    let p := tip tr q.val e.author
    let result := l.publication p e k
    Exact tr (l.push (creation tr q) msg) φ (q.val+1) ∧
      charge l.sites msg + result.2 ≤ pubBound g e p ∧
      (Stage.sourceVersion db g e.author = none →
        result.1 = Work.rebuild ((Stage.listAt (g.publish e) (Roster.post g e)).map (φ e.author))) ∧
      (∀ id, p = some id → ∃ j, g.inbox e.author = g.dag.atEvent j ∧ address st j = id ∧
        Stage.sourceVersion db g e.author = some (db j) ∧
        result.1 = Work.revise id ((oldSlot g e).map (φ e.author))) := by
  obtain ⟨after,work⟩ := ok.issue tr hit
  have valid := ok.before tr e.author
  have split := source_eq tr q e.author
  let installed := (l.sites e.author).single e.author
    ((l.sites e.author).make e (φ e.author (tr.idx q).state.hist.rank))
  have post := (valid.issue (e := e)).1.snapshot
  dsimp only
  refine ⟨after,Nat.add_le_add work ?_,?_,?_⟩
  · cases p : tip tr q.val e.author with
    | none => exact post.2
    | some id => exact (valid.prepared (e := e) id installed).2
  · intro no
    rw [split.1.mpr no]
    rw [show Roster.post (tr.idx q).state.hist e =
        ((tr.idx q).state.hist.publish e).inbox e.author from History.publish_slice _ _]
    exact congrArg Work.rebuild post.1
  intro id on
  obtain ⟨j,view,name,prior⟩ := (split.2 id).mp on
  rw [on]
  exact ⟨j,view,name,prior,(valid.prepared (e := e) id installed).1⟩

end BeeKEMVariants.Dynamic.Maintained
