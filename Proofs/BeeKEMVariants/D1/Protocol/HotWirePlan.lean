module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWireRead

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

inductive Mode where
  | wait
  | ordinary
  | reject
  | merge
  deriving DecidableEq

def candidate (x : Fin M) (ev : Event (Fin M)) (pending : Bool) :=
  Policy.invited x ev || (Policy.removed x ev && pending)

def mode (x : Fin M) (f : Stamp.Fields (Fin M)) (pending : Bool) :
    Option D1Paid.Flags → Mode
  | none => .wait
  | some bits =>
    if bits.predecessor then .ordinary
    else if bits.paid && candidate x f.packet.event pending then .merge else .reject

def stage (q b : Fin Q) (e : Event (Fin M)) (x : Fin M)
    (xs : List (D1Wire.Meta.Item M)) (db : Cache (Fin M)) :=
  mode x (Stamp.fields tr b e) (Home.cache tr q.val x).pending
    (inspect (cells tr q.val b e x xs db))

def credit (q : Fin Q) (x : Fin M) (i : ℕ) :=
  let g := (tr.idx q).state.hist
  Policy.paid g.dag g.event (g.inbox x) x i

def requested (q : Fin Q) (x : Fin M) (i : ℕ) :=
  let g := (tr.idx q).state.hist
  candidate x (g.event i) (Home.cache tr q.val x).pending

def gate (q : Fin Q) (x : Fin M) (i : ℕ) :=
  let g := (tr.idx q).state.hist
  Policy.ready g.dag g.event g.seen g.inbox i x

variable {xs : List (D1Wire.Meta.Item M)} {db : Cache (Fin M)}

theorem stage_wait (q b : Fin Q) (e : Event (Fin M)) (x : Fin M)
    (absent : ¬ Ready db (.real (Sig := Unit) (D1Wire.Meta.causal tr b e))) :
    stage tr q b e x xs db = .wait := by
  rw [stage,(waiting tr q.val b e x).mpr absent,mode]

theorem stage_eq (src : Home.Origin tr q.val i b r e)
    (path : Path (D1Wire.Meta.pool tr q.val) (fun _ ↦ none) xs db)
    (ready : Ready db (.real (Sig := Unit) (D1Wire.Meta.causal tr b e))) (x : Fin M) :
    stage tr q b e x xs db =
      if (tr.idx q).state.hist.dag.past i ⊆ (tr.idx q).state.hist.inbox x then .ordinary
      else if credit tr q x i && requested tr q x i then .merge else .reject := by
  have pub : tr.Posted b e := Index.event_iff.mpr src.actual
  have pkt := (Stamp.packet tr b e).trans (Home.at_packet tr src)
  rw [stage,exact_flags tr pub src.before q.isLt.le path ready x,mode,
    ← src.rank,← tr.old,pkt]
  dsimp only [D1Paid.checks,credit,requested,Permit.packet,Permit.issue]
  simp only [decide_eq_true_eq]
  rfl

theorem need (gap : ¬ Home.Ordinary tr q x i) (ok : gate tr q x i = true) :
    credit tr q x i = true ∧ requested tr q x i = true := by
  simp only [gate,Policy.ready,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨paid,other⟩ := ok.2.resolve_left (fun h ↦ gap h.2)
  refine ⟨paid,?_⟩
  simp only [requested,candidate,Bool.or_eq_true,Bool.and_eq_true]
  rcases other with grant | ⟨⟨removed,pending⟩,_⟩
  · exact .inl (Policy.invited_iff.mpr (Policy.live_iff.mp grant).grant)
  exact .inr ⟨removed,((Home.atRound tr q).fits x).pending.trans pending⟩

theorem decision (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = some i) :
    (tr.idx q).plan (tr.cmd q) = (if gate tr q x i then .receive x i else .deny) := by
  rw [cmd,Index.plan,Ledger.plan,Ledger.delivery,idx,gate]
  simp only [Option.filter]
  split <;> rfl

def Refused (q : Fin Q) : Prop :=
  (tr.idx q).plan (tr.cmd q) = .deny ∧ Home.cache tr (q.val+1) = Home.cache tr q.val ∧
  (tr.base (q.val+1)).state.hist = (tr.idx q).state.hist

theorem refused (hit : (tr.idx q).plan (tr.cmd q) = .deny) : Refused tr q := by
  refine ⟨hit,?_,?_⟩
  · rw [Home.cache_step]
    unfold Home.advance
    dsimp only
    rw [hit]
    rfl
  rw [tr.ending,Trace.after,Index.history,hit]
  rfl

theorem reject (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = some i)
    (gap : ¬ Home.Ordinary tr q x i) (no : ¬ (credit tr q x i && requested tr q x i) = true) :
    Refused tr q := by
  apply refused
  rw [decision tr cmd idx,ite_eq_right]
  intro h
  apply no
  rw [Bool.and_eq_true]
  exact need tr gap h

theorem unknown (cmd : tr.cmd q = .inr (.deliver a j x))
    (miss : (tr.idx q).state.index a j = none) : Refused tr q := by
  apply refused
  rw [cmd,Index.plan,Permit.delivery_missing miss]

end Proofs.BeeKEM.Variants.C1.HotWire
