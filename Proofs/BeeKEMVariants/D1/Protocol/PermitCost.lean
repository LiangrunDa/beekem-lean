module

public import Proofs.BeeKEMVariants.D1.Protocol.PermitOrigin

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Permit

open Security

variable {U : Type} [DecidableEq U] {g h : History U} {s t : View}
    {i j : Nat} {a x y creator : U} {e : Event U} {st : Ledger.State U}
    {r : Request U}

def subject : Event U → U
  | .grant _ x | .remove _ x | .join x | .update x => x

structure Change (U : Type) where
  first : Bool
  pending : Bool
  width : Nat
  key : U
  counts : Count
  last : Option Stamp

def write (c : Home U) (d : Change U) : Home U :=
  ⟨d.first,d.pending,⟨d.width,Function.update c.tally.get d.key d.counts⟩,
    Function.update c.last d.key d.last⟩

theorem write_other (c : Home U) (d : Change U) (ne : x ≠ d.key) :
    (write c d).tally.get x = c.tally.get x ∧ (write c d).last x = c.last x := by
  simp [write, Function.update_of_ne ne]

def bump (e : Event U) (n : Count) : Count :=
  match e with
  | .join _ => { n with joins := n.joins + 1 }
  | .remove _ _ => { n with drops := n.drops + 1 }
  | _ => n

def lengthen (e : Event U) (width : Nat) := if e.structural then width+1 else width

def send (e : Event U) (width : Nat) (me dest : Row) : Packet U × Change U :=
  let label := stamp me.counts dest.counts
  let grant := Policy.invited (subject e) e
  (⟨e,width,if grant then label else (0,0,0)⟩,
   ⟨false,false,lengthen e width,subject e,bump e dest.counts,
    if grant then some label else dest.last⟩)

theorem send_value (c : Home U) (e : Event U) (p q : Option Nat) :
    let result := send e c.tally.size (row c e.author p) (row c (subject e) q)
    result.1 = issue c.tally e ∧ write c result.2 = c.sent e := by
  cases e <;>
    simp [send, row, Policy.invited, subject, Event.author, Event.structural, issue, write,
      Home.sent, lengthen, bump, push, save]

def land (x : U) (p : Packet U) (width : Nat) (me dest : Row) : Change U :=
  ⟨me.first,nextPending x p.event (entered x p me.position),lengthen p.event width,
    subject p.event,bump p.event dest.counts,dest.last⟩

theorem land_value (c : Home U) (x : U) (p : Packet U) (q t : Option Nat) :
    let result := land x p c.tally.size (row c x q) (row c (subject p.event) t)
    let v := single x p (row c x q)
    write c result = c.accept x v.event v.inside v.delta := by
  obtain ⟨e,w,l⟩ := p
  cases e <;> simp [land, row, subject, Event.structural, write,
    Home.accept, lengthen, bump, push, single]

theorem publish_reads (h : Roster.Permit g creator r e) :
    (e.author,e.author) ∈ reads r ∧ (e.author,subject e) ∈ reads r := by
  cases r with
  | add a x =>
    obtain ⟨_,_,_,rfl⟩ := Policy.grant_iff.mp h
    simp [reads, subject, Event.author]
  | remove a x =>
    obtain ⟨_,_,_,rfl⟩ := Policy.remove_iff.mp h
    simp [reads, subject, Event.author]
  | update a =>
    have eq := Policy.update_row h
    cases e <;> simp_all [reads, subject, Event.author, Event.row]
  | _ => cases h

variable {homes : U → Home U}

theorem Valid.send_at (ok : Valid st homes) {db : U → U → Row}
    (read : ∀ p ∈ reads r, db p.1 p.2 = expected st.hist homes p.1 p.2)
    (hit : Permit.permit db r = some e) :
    let result := send e (homes e.author).tally.size
      (db e.author e.author) (db e.author (subject e))
    result.1 = packet (Ledger.step st r).hist st.hist.rank ∧
    Valid (Ledger.step st r)
      (Function.update homes e.author (write (homes e.author) result.2)) := by
  have pub := (ok.plan_publish read).mpr hit
  obtain ⟨_,_,auth⟩ := Ledger.publish_origin pub
  obtain ⟨me,other⟩ := publish_reads auth
  have go := ok.step (v := none) r (by rw [pub]; trivial)
  rw [pub, advance] at go
  dsimp only
  simp only [read (e.author,e.author) me, read (e.author,subject e) other, expected]
  have pair := send_value (homes e.author) e (seat st.hist (st.hist.inbox e.author) e.author)
    (seat st.hist (st.hist.inbox e.author) (subject e))
  exact ⟨pair.1.trans (ok.packet_at pub), by rw [pair.2]; exact go⟩

def touches (x : U) (p : Packet U) := [x,p.event.author,subject p.event]

omit [DecidableEq U] in
theorem touches_length (x : U) (p : Packet U) : (touches x p).length = 3 := rfl

def route (x : U) (p : Packet U) (done : Bool) (width : Nat) (db : U → Row) :
    Option (Change U) :=
  match (touches x p).map db with
  | [me,sponsor,dest] =>
    if ordinary x p done me sponsor then some (land x p width me dest) else none
  | _ => none

theorem route_eq (x : U) (p : Packet U) (done : Bool) (width : Nat) (db : U → Row) :
    route x p done width db = if accepts x p done db then
      some (land x p width (db x) (db (subject p.event))) else none := rfl

theorem Valid.route_at (ok : Valid st homes) {n : Nat} {db : U → Row}
    {p : Packet U} {done : Bool} (idx : st.index a n = some i)
    (full : st.hist.dag.past i ⊆ st.hist.inbox x)
    (stampOK : p = packet st.hist i) (tracked : done = decide (i ∈ st.hist.inbox x))
    (read : ∀ y ∈ touches x p, db y = expected st.hist homes x y) :
    let result := route x p done (homes x).tally.size db
    Ledger.plan st (.deliver a n x) = (if result.isSome then .receive x i else .deny) ∧
      Valid (Ledger.step st (.deliver a n x))
        (result.elim homes fun d ↦ Function.update homes x (write (homes x) d)) := by
  have need : ∀ y ∈ calls x p, db y = expected st.hist homes x y := by
    intro y hy
    apply read
    simp [touches, calls] at hy ⊢
    exact hy.imp_right Or.inl
  have plan := ok.plan_deliver idx full stampOK tracked need
  dsimp only
  rw [route_eq]
  by_cases yes : accepts x p done db = true
  · rw [ite_eq_left yes] at plan ⊢
    refine ⟨plan,?_⟩
    have go := ok.ordinary_step plan full
    simp only [Option.elim, read x (by simp [touches]),
      read (subject p.event) (by simp [touches])]
    rw [stampOK]
    have exactChange := land_value (homes x) x (packet st.hist i)
      (seat st.hist (st.hist.inbox x) x)
      (seat st.hist (st.hist.inbox x) (subject (packet st.hist i).event))
    simp only [expected]
    rw [exactChange]
    exact go
  rw [ite_eq_right yes] at plan ⊢
  have go := ok.step (v := none) (.deliver a n x) (by rw [plan]; trivial)
  rw [plan] at go
  exact ⟨plan,go⟩

def dispatch (r : Request U) (width : Nat) (db : U → U → Row) :
    Option (Event U × Packet U × Change U) :=
  let args := (reads r).map fun p ↦ db p.1 p.2
  match evaluate r args, args with
  | some e, [me,dest] => some (e,send e width me dest)
  | some e, [me] => some (e,send e width me me)
  | _,_ => none

theorem dispatch_eq (r : Request U) (width : Nat) (db : U → U → Row) :
    dispatch r width db = (permit db r).map
      (fun e ↦ (e,send e width (db e.author e.author) (db e.author (subject e)))) := by
  cases r <;> simp only [dispatch, permit, reads, List.map_cons, List.map_nil, evaluate, Option.map_none] <;>
    split_ifs <;> rfl

theorem Valid.dispatch_at (ok : Valid st homes) {db : U → U → Row}
    (read : ∀ p ∈ reads r, db p.1 p.2 = expected st.hist homes p.1 p.2)
    (hit : Ledger.plan st r = .publish e) :
    ∃ d, dispatch r (homes e.author).tally.size db =
      some (e, packet (Ledger.step st r).hist st.hist.rank,d) ∧
      Valid (Ledger.step st r) (Function.update homes e.author (write (homes e.author) d)) := by
  have allow := (ok.plan_publish read).mp hit
  obtain ⟨eq,go⟩ := ok.send_at read allow
  refine ⟨_,?_,go⟩
  rw [dispatch_eq, allow, ← eq]
  rfl

end Proofs.BeeKEM.Variants.C1.Permit
