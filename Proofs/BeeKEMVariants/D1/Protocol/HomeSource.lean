module

public import Proofs.BeeKEMVariants.D1.Protocol.HomePrefix

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Home

open Security
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

theorem progress (le : j ≤ n) (bound : n ≤ Q) :
    Ledger.Progress (tr.base j).state (tr.base n).state := by
  induction le with
  | refl => exact .refl _
  | @step m _ ih =>
    let p : Fin Q := ⟨m,bound⟩
    have inc := tr.log_inc p
    rw [tr.old] at inc
    exact (ih p.isLt.le).trans inc

theorem actual_publish (pub : (tr.idx q).plan (tr.cmd q) = .publish e) :
    ∃ u, tr.cmd q = .inr u ∧ Ledger.plan (tr.idx q).state u = .publish e := by
  cases h : tr.cmd q with
  | inl _ => rw [h,Index.plan] at pub; contradiction
  | inr u =>
    rw [h,Index.plan] at pub
    exact ⟨u,rfl,pub⟩

def issued (b : Fin Q) (ev : Event (Fin M)) : Permit.Packet (Fin M) :=
  Permit.issue (cache tr b.val ev.author).tally ev

def address (b : Fin Q) (ev : Event (Fin M)) :=
  (tr.idx b).state.count ev.author + 1

theorem sent (pub : (tr.idx q).plan (tr.cmd q) = .publish e) (lt : q.val < n)
    (bound : n ≤ Q) :
    (tr.base n).state.index e.author (address tr q e) = some (tr.idx q).state.hist.rank ∧
    issued tr q e = Permit.packet (tr.base n).state.hist (tr.idx q).state.hist.rank := by
  obtain ⟨u,cmd,hit⟩ := actual_publish tr pub
  have inc := progress tr (show q.val+1 ≤ n from lt) bound
  rw [after_request tr cmd] at inc
  have idx := Ledger.publish_index hit
  have known := (Ledger.index_sound idx).1
  exact ⟨inc.index idx, ((atRound tr q).packet_at hit).trans
    (Permit.packet_stable inc.hist known).symm⟩

structure Origin (n i : ℕ) (b : Fin Q) (u : Request (Fin M)) (ev : Event (Fin M)) : Prop where
  before : b.val < n
  lookup : Birth.lookup tr.flags i = some b
  localLookup : Birth.lookup (tr.base n).sent i = some b
  cmd : tr.cmd b = .inr u
  actual : (tr.idx b).plan (tr.cmd b) = .publish ev
  rank : i = (tr.idx b).state.hist.rank
  index : (tr.base n).state.index ev.author (address tr b ev) = some i
  packet : issued tr b ev = Permit.packet (tr.base n).state.hist i

theorem origin (n : ℕ) (bound : n ≤ Q) (hi : i ∈ (tr.base n).state.hist.seen) :
    ∃ b u ev, Origin tr n i b u ev := by
  obtain ⟨b,lt,hit,localHit⟩ := (tr.sound n bound).old hi
  have someEvent : ((tr.idx b).event (tr.cmd b)).isSome := Birth.lookup_real hit
  obtain ⟨ev,pub⟩ := Option.isSome_iff_exists.mp someEvent
  have born := (tr.certified b).born (u := tr.cmd b) rfl pub
  have eq := Birth.lookup_unique hit born
  obtain ⟨u,cmd,_⟩ := actual_publish tr (Index.event_iff.mp pub)
  obtain ⟨idx,pkt⟩ := sent tr (Index.event_iff.mp pub) lt bound
  exact ⟨b,u,ev,lt,hit,localHit,cmd,Index.event_iff.mp pub,eq,
    by rw [eq]; exact idx, by rw [eq]; exact pkt⟩

theorem unique {b b' : Fin Q} {r' : Request (Fin M)} {e' : Event (Fin M)}
    (h : Origin tr n i b r e) (h' : Origin tr n i b' r' e') :
    b = b' ∧ r = r' ∧ e = e' := by
  have eq := Option.some.inj (h.localLookup.symm.trans h'.localLookup)
  subst b'
  exact ⟨rfl, Sum.inr.inj (h.cmd.symm.trans h'.cmd),
    Ledger.Decision.publish.inj (h.actual.symm.trans h'.actual)⟩

theorem at_index (idx : (tr.idx q).state.index a j = some i) :
    ∃ b u ev, Origin tr q.val i b u ev ∧ (a,j) = (ev.author,address tr b ev) := by
  rw [tr.old] at idx
  obtain ⟨b,u,ev,h⟩ := origin tr q.val q.isLt.le (Ledger.index_sound idx).1
  refine ⟨b,u,ev,h,?_⟩
  obtain ⟨creator,own,found⟩ := Option.bind_eq_some_iff.mp idx
  have also := h.index
  rw [Ledger.State.index,own] at also
  exact History.index_unique found also

theorem at_packet {b : Fin Q} (h : Origin tr q.val i b r e) :
    issued tr b e = Permit.packet (tr.idx q).state.hist i := by
  rw [tr.old]
  exact h.packet

end Proofs.BeeKEM.Variants.C1.Home
