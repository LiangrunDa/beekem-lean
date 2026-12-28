module

public import Proofs.BeeKEM.Security.PhaseCostJournal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Meter

open Cost (Tick ViewBound)
open Cost.Exposed (size)

variable {U : Type} [DecidableEq U] {P : Suite} {n d : Nat}

def issued (g : Option (Row U)) : Answer U P n → Nat
  | .inl (.published ..) => g.elim 0 fun t ↦ nextId t.seen
  | _ => 0

theorem issued_value (g : Seen U P) (a : Answer U P n) :
    issued (g.map row) a = Phase.issue g a := by
  rcases a with a | a
  · cases a <;> cases g <;> rfl
  · rfl

def locate (g : Option (Row U)) (u : U) (c : Nat) : Tick Nat :=
  match g with
  | none => ⟨0,2⟩
  | some t =>
    let xs := t.sent u
    let base := if u = t.creator then 1 else 0
    let op := if base < c then xs[c-base-1]? else none
    ⟨op.getD 0,xs.length*2+10⟩

theorem locate_value (g : Seen U P) (u : U) (c : Nat) :
    (locate (g.map row) u c).value = (g.bind fun t ↦ t.index u c).getD 0 := by
  cases g <;> rfl

theorem locate_steps (g : Seen U P) (u : U) (c : Nat) :
    (locate (g.map row) u c).steps ≤ size g*2+10 := by
  cases g with
  | none => exact Nat.le_trans (by decide : 2 ≤ 10) (Nat.le_add_left _ _)
  | some t => exact Nat.add_le_add_right (Nat.mul_le_mul_right 2 (sent_bound t u)) 10

def note (g : Option (Row U)) (r : Request U) (a : Answer U P n) : Tick (Query U) :=
  match r with
  | .create u _ => ⟨.create u 0,3⟩
  | .add u x => ⟨.add u x (issued g a),8⟩
  | .remove u x => ⟨.remove u x (issued g a),8⟩
  | .update u => ⟨.update u (issued g a),8⟩
  | .challenge u c =>
    let v := locate g u c
    ⟨.challenge u c v.value,v.steps+3⟩
  | .reveal u c => ⟨.reveal u c,3⟩
  | .deliver u c x => ⟨.deliver u c x,3⟩
  | .compromise u => ⟨.compromise u (g.elim ∅ fun t ↦ t.inbox u),5⟩

theorem note_value (g : Seen U P) (r : Request U) (a : Answer U P n) :
    (note (g.map row) r a).value = Phase.record g r a := by
  cases r <;> simp only [note,Phase.record,issued_value,locate_value]
  cases g <;> rfl

theorem note_steps (g : Seen U P) (r : Request U) (a : Answer U P n) :
    (note (g.map row) r a).steps ≤ size g*2+13 := by
  cases r with
  | challenge u c => exact Nat.add_le_add_right (locate_steps g u c) 3
  | _ => simp only [note]; omega

theorem record_view {g : Seen U P} {qs : List (Query U)} (r : Request U)
    (a : Answer U P n) (room : size g ≤ d) (ok : ViewBound qs d) :
    ViewBound (Phase.record g r a :: qs) (d+1) := by
  intro x s hit
  rcases List.mem_cons.mp hit with h | h
  · cases r <;> simp only [Phase.record] at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := Query.compromise.inj h
    cases g with
    | none => exact Nat.zero_le _
    | some t => exact (Finset.card_le_card (t.sub _)).trans (room.trans (Nat.le_succ _))
  · exact (ok _ _ h).trans (Nat.le_succ _)

structure Cache (U : Type) [DecidableEq U] (P : Suite) where
  data : Option (Row U)
  valid : ∃ g : Seen U P, g.map row = data

def store (g : Seen U P) : Cache U P := ⟨g.map row,g,rfl⟩

def links (c : Option (Row U)) : Nat → View := c.elim (fun _ ↦ ∅) Row.past

theorem links_value (g : Seen U P) : links (g.map row) = (Public.graph (g,∅)).past := by
  cases g <;> rfl

def Cache.graph (c : Cache U P) : DAG where
  past := links c.data
  ranked := by
    obtain ⟨g,eq⟩ := c.valid
    rw [← eq,links_value]
    exact (Public.graph (g,∅)).ranked
  trans := by
    obtain ⟨g,eq⟩ := c.valid
    rw [← eq,links_value]
    exact (Public.graph (g,∅)).trans

theorem store_graph (g : Seen U P) : (store g).graph = Public.graph (g,∅) := by
  cases g <;> rfl

def save (c : Cache U P) (r : Request U) (a : Answer U P n) : Tick (Cache U P) :=
  let out := next c.data r a
  ⟨⟨out.value,by
    obtain ⟨g,eq⟩ := c.valid
    exact ⟨Phase.advance g r a, by rw [← next_value,eq]⟩⟩,out.steps⟩

theorem save_value (g : Seen U P) (r : Request U) (a : Answer U P n) :
    (save (store g) r a).value = store (Phase.advance g r a) := by
  simp only [save,store,next_value]

end Proofs.BeeKEM.Security.Live.Phase.Meter
