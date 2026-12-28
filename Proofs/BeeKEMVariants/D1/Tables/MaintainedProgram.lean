module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedPublish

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

def work (old new : Local M) (heads : Fin M → Option (Name (Fin M))) :
    Input M → (Option (Work M) × Nat)
  | .publish e _ =>
    let w := prepare (heads e.author) (old.sites e.author) (new.sites e.author) e
    (some w.1,w.2)
  | _ => (none,0)

def execute (l : Local M) (made : Option (Fin M)) (heads : Fin M → Option (Name (Fin M)))
    (m : Input M) :=
  let new := l.push made m
  (new,(work l new heads m).1)

def homePass : Input M → Nat
  | .deliver _ as => 3 * as.length + 3
  | _ => 1

def expense (l : Local M) (made : Option (Fin M)) (heads : Fin M → Option (Name (Fin M)))
    (m : Input M) :=
  charge l.sites m + (work l (l.push made m) heads m).2 + homePass m

def boundFor (g : Variants.C1.History (Fin M)) (heads : Fin M → Option (Name (Fin M))) :
    Ledger.Decision (Fin M) → Nat
  | .publish e => pubBound g e (heads e.author) + 1
  | .receive x i => receiveBound g x i + (3*(gap g x i).card + 3)
  | _ => 1

def price (b : Fin Q) := boundFor (tr.idx b).state.hist (tip tr b.val)
  ((tr.idx b).plan (tr.cmd b))

theorem work_publish (l : Local M) (made : Option (Fin M))
    (heads : Fin M → Option (Name (Fin M))) (e : Variants.C1.Event (Fin M)) (slot : Nat) :
    let m := Input.publish e slot
    let emit := l.publication (heads e.author) e slot
    work l (l.push made m) heads m = (some emit.1,emit.2) := by
  dsimp only [work,Local.push,step]
  rw [Function.update_self]
  rfl

variable {l : Local M}

theorem Exact.execute (ok : Exact tr l φ q.val)
    (src : Supplied (tr.idx q).state.hist φ msg ((tr.idx q).plan (tr.cmd q))) :
    let heads := tip tr q.val
    let made := creation tr q
    let out := Maintained.execute l made heads msg
    Exact tr out.1 φ (q.val+1) ∧ expense l made heads msg ≤ price tr q := by
  refine ⟨(ok.push tr src).1,?_⟩
  dsimp only [expense,price]
  cases hit : (tr.idx q).plan (tr.cmd q) with
  | publish e =>
    rw [hit,Supplied] at src
    rw [src,work_publish]
    exact Nat.add_le_add (ok.publication tr hit).2.1 le_rfl
  | receive x i =>
    rw [hit,Supplied] at src
    obtain ⟨as,rfl,data⟩ := src
    change charge l.sites (.deliver x as) + 0 + (3*as.length+3) ≤ _
    rw [Nat.add_zero,data.length]
    exact Nat.add_le_add (ok.arrive tr hit data).2 le_rfl
  | _ =>
    rw [hit] at src
    change msg = .quiet at src
    rw [src]
    exact le_rfl

theorem Exact.dispatch_output (ok : Exact tr l φ q.val)
    (hit : (tr.idx q).plan (tr.cmd q) = .publish e) :
    let st := (tr.idx q).state
    let db := (tr.idx q).book
    let hdr := tip tr q.val
    let msg := Input.publish e (φ e.author st.hist.rank)
    let out := Maintained.execute l (creation tr q) hdr msg
    (Stage.sourceVersion db st.hist e.author = none →
        out.2 = some (.rebuild ((Stage.listAt (st.hist.publish e)
          (Roster.post st.hist e)).map (φ e.author)))) ∧
    (∀ v, Stage.sourceVersion db st.hist e.author = some v →
      ∃ j, st.hist.inbox e.author = st.hist.dag.atEvent j ∧ db j = v ∧
        out.2 = some (.revise (address st j) ((oldSlot st.hist e).map (φ e.author)))) := by
  obtain ⟨_,_,reset,single⟩ := ok.publication tr hit
  dsimp only [Maintained.execute]
  rw [work_publish]
  refine ⟨fun no ↦ congrArg some (reset no),?_⟩
  intro v source
  obtain ⟨j,_,eq,db⟩ := Stage.sourced source
  have p := ((source_eq tr q e.author).2 _).mpr ⟨j,eq,rfl,by rw [db]; exact source⟩
  obtain ⟨_,_,_,_,use⟩ := single _ p
  exact ⟨j,eq,db,congrArg some use⟩

end BeeKEMVariants.Dynamic.Maintained
