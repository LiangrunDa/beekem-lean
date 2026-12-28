module

public import Proofs.BeeKEMVariants.D1.Protocol.PermitHome

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Permit

open Security

variable {U : Type} [DecidableEq U] {g h : History U} {s t : View}
    {i j : Nat} {a x y creator : U} {e : Event U} {st : Ledger.State U}
    {r : Request U}

def seat (g : History U) (s : View) (x : U) : Option Nat :=
  if Policy.active g.dag g.event s x then some (Threshold.tau g.dag g.event s x) else none

@[simp] theorem seat_active (g : History U) (s : View) (x : U) :
    (seat g s x).isSome = Policy.active g.dag g.event s x := by
  cases hit : Policy.active g.dag g.event s x <;> simp [seat, hit]

theorem seat_table {key : U → Nat} {xs : List U}
    (table : Threshold.Table g.dag g.event s key xs)
    {inside : Bool} (hit : inside = true ↔ x ∈ xs) :
    (if inside then some (key x) else none) = seat g s x := by
  simp only [seat, Policy.active_iff, ← table.listed, hit]
  split
  · exact congrArg some (table.correct x ‹_›)
  rfl

structure Row where
  first : Bool
  pending : Bool
  counts : Count
  last : Option Stamp
  position : Option Nat

def row (c : Home U) (x : U) (p : Option Nat) : Row :=
  ⟨c.first,c.pending,c.tally.get x,c.last x,p⟩

def expected (g : History U) (homes : U → Home U) (a x : U) : Row :=
  row (homes a) x (seat g (g.inbox a) x)

def reads : Request U → List (U × U)
  | .add a x | .remove a x => [(a,a),(a,x)]
  | .update a => [(a,a)]
  | _ => []

omit [DecidableEq U] in
theorem reads_le (r : Request U) : (reads r).length ≤ 2 := by cases r <;> simp [reads]

def evaluate : Request U → List Row → Option (Event U)
  | .add a x, [me,other] =>
    if me.position.isSome && !other.position.isSome && decide (a ≠ x)
    then some (.grant a x) else none
  | .remove a x, [me,other] =>
    let can := revokes me.position.isSome other.position.isSome
      (stamp me.counts other.counts) other.last
    if me.position.isSome && (other.position.isSome || can) && decide (a ≠ x)
    then some (.remove a x) else none
  | .update x, [me] =>
    if me.position.isSome then some (.update x)
    else if me.first || me.pending then some (.join x) else none
  | _,_ => none

def permit (db : U → U → Row) (r : Request U) :=
  evaluate r ((reads r).map fun p ↦ db p.1 p.2)

theorem permit_agree {db db' : U → U → Row}
    (h : ∀ p ∈ reads r, db p.1 p.2 = db' p.1 p.2) :
    permit db r = permit db' r := congrArg (evaluate r) (List.map_congr_left h)

structure Valid (s : Ledger.State U) (homes : U → Home U) : Prop where
  control : Ledger.Valid s
  good : Good s.hist
  fits : ∀ a, Fits s.owner s.hist a (homes a)

variable {homes : U → Home U} {db : U → U → Row}

theorem Valid.revoke (ok : Valid st homes) (a x : U) :
    revokes (expected st.hist homes a a).position.isSome
      (expected st.hist homes a x).position.isSome
      (stamp (expected st.hist homes a a).counts (expected st.hist homes a x).counts)
      (expected st.hist homes a x).last =
      Policy.revocable st.hist.dag st.hist.event (st.hist.inbox a) a x := by
  simp only [expected, row, seat_active, (ok.fits a).tally]
  exact (ok.fits a).last x |>.revoke ok.good

theorem Valid.permit (ok : Valid st homes) (r : Request U) :
    Permit.permit (expected st.hist homes) r = Ledger.permit st r := by
  cases own : st.owner with
  | none =>
    have empty := ok.control.empty own
    cases r <;>
      simp [Permit.permit, reads, evaluate, expected, row, seat_active,
        empty_active empty, (ok.fits _).first, (ok.fits _).pending, startRight, empty_pending empty,
        Ledger.permit, own]
  | some creator =>
    have first (x : U) : (homes x).first = decide (st.hist.seen = ∅ ∧ creator = x) := by
      simp [(ok.fits x).first, startRight, own]
    cases r <;> simp only [Permit.permit, reads, List.map_cons, List.map_nil, evaluate,
      ok.revoke, Ledger.permit, own, Option.bind, Policy.publish, Policy.canGrant,
      Policy.canRemove] <;> simp only [expected, row, seat_active, first, (ok.fits _).pending] <;> rfl

theorem Valid.local_permit (ok : Valid st homes)
    (read : ∀ p ∈ reads r, db p.1 p.2 = expected st.hist homes p.1 p.2) :
    Permit.permit db r = Ledger.permit st r :=
  (permit_agree read).trans (ok.permit r)

theorem Valid.plan_publish (ok : Valid st homes)
    (read : ∀ p ∈ reads r, db p.1 p.2 = expected st.hist homes p.1 p.2) :
    Ledger.plan st r = .publish e ↔ Permit.permit db r = some e := by
  rw [ok.local_permit read]
  constructor
  · intro hit
    exact Ledger.origin hit
  intro hit
  obtain ⟨_,_,auth⟩ := Option.bind_eq_some_iff.mp hit
  cases r with
  | add _ _ | remove _ _ | update _ => simp [Ledger.plan, hit, Option.elim]
  | _ => cases auth

end Proofs.BeeKEM.Variants.C1.Permit
