module

public import Proofs.BeeKEMVariants.D1.Stage.Planned
public import Proofs.BeeKEMVariants.D1.Protocol.Ledger

@[expose] public section

namespace BeeKEMVariants.Dynamic.Stage
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster
variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {g : Variants.C1.History (Fin M)}
    {r : Request (Fin M)} {creator : Fin M}

abbrev Command (M : ℕ) := Bool ⊕ Request (Fin M)

structure Index (Q M : ℕ) where
  book : Book Q M
  state : Ledger.State (Fin M)
  sent : Fin Q → Bool

namespace Index

def start (Q : ℕ) (anchor : Fin M) : Index Q M :=
  ⟨fun _ ↦ blank Q M,Ledger.init anchor,fun _ ↦ false⟩

def plan (c : Index Q M) : Command M → Ledger.Decision (Fin M)
  | .inl _ => .deny
  | .inr u => Ledger.plan c.state u

def event (c : Index Q M) (u : Command M) : Option (Variants.C1.Event (Fin M)) :=
  match c.plan u with
  | .publish a => some a
  | _ => none

def live (c : Index Q M) (u : Command M) := ((c.event u).bind Event.row).isSome

def amend (c : Index Q M) (q : Fin Q) (u : Command M) :=
  Function.update c.sent q (c.event u).isSome

def work (c : Index Q M) (q : Fin Q) (u : Command M) : Version Q M :=
  match c.event u with
  | some a => publish c.book q c.state.hist a
  | none => blank Q M

def next (c : Index Q M) (q : Fin Q) (u : Command M) : Index Q M where
  state := match u with
    | .inl _ => c.state
    | .inr r => Ledger.step c.state r
  book := match c.event u with
    | some _ => Function.update c.book c.state.hist.rank (c.work q u)
    | none => c.book
  sent := c.amend q u

def target (c : Index Q M) (q : Fin Q) (u : Command M) (o : ℕ) (s : Bool) :
    Option (Addr Q M) :=
  let v := c.work q u
  let t := v.addresses (c.amend q u) q
  if o = M then
    if c.live u && !s then some (ref (t 1)) else none
  else if M-o ∈ v.dirty then some (ref (t (side (M-o) s))) else none

def active (c : Index Q M) (q : Fin Q) (u : Command M) (o : ℕ) :=
  if o = 0 ∨ o = M then c.live u else decide (M-o ∈ (c.work q u).dirty)

variable {c : Index Q M} {u : Command M} {i : ℕ}

theorem origin (h : c.event u = some a) :
    ∃ r creator, u = .inr r ∧ Permit c.state.hist creator r a := by
  cases u with
  | inl b => contradiction
  | inr r =>
    unfold event at h
    dsimp only [plan] at h
    split at h
    · rename_i x e
      obtain rfl := Option.some.inj h
      obtain ⟨w,_,p⟩ := Ledger.publish_origin e
      exact ⟨_,w,rfl,p⟩
    contradiction

theorem live_iff :
    c.live u ↔ ∃ a, c.event u = some a ∧ a.row.isSome := by
  cases e : c.event u <;> simp [live,e]

theorem work_ok (cat : Catalog c.state.hist c.book) (h : c.event u = some a) (q : Fin Q) :
    (c.work q u).ok (after c.state.hist a) := by
  obtain ⟨_,_,_,p⟩ := origin h
  rw [work,h]
  exact publish_ok q cat p

theorem work_pos (cat : Catalog c.state.hist c.book) (h : c.event u = some a) (q : Fin Q) :
    0 < (c.work q u).n := by
  obtain ⟨_,_,_,p⟩ := origin h
  exact Version.pos (work_ok cat h q) p

theorem target_parent (hi : i ∈ parents (c.work q u).n) (nm : (c.work q u).n ≤ M)
    (dirty : i ∈ (c.work q u).dirty) (s : Bool) :
    c.target q u (M-i) s = some (ref (((c.work q u).addresses (c.amend q u) q) (side i s))) := by
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp hi
  simp [target,show M-i ≠ M by omega,show M-(M-i) = i by omega,dirty]

theorem target_root (q : Fin Q) (h : c.live u) :
    c.target q u M false = some (ref (((c.work q u).addresses (c.amend q u) q) 1)) := by
  simp [target,h]

theorem target_skip (q : Fin Q) (c : Index Q M) (u : Command M) :
    c.target q u M true = none := by simp [target]

end Index

end BeeKEMVariants.Dynamic.Stage
