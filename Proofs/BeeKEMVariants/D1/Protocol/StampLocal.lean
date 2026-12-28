module

public import Proofs.BeeKEMVariants.D1.Protocol.StampGate

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Stamp

open Security
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

def nextOwn (x : Fin M) (t width : ℕ) (f : Fields (Fin M)) : ℕ :=
  let e := f.packet.event
  if e.structural then
    if Boundary.target e = some x ∨ f.structural < t then width+1 else t
  else t

def threshold (st : Ledger.State (Fin M)) (x : Fin M) :=
  Threshold.tau st.hist.dag st.hist.event (st.hist.inbox x) x

theorem counter (q : Fin Q) (x : Fin M) :
    (tr.base (q.val+1)).state.count x =
      Head.LocalName.Hot.bump x ((tr.idx q).state.count x) ((tr.idx q).plan (tr.cmd q)) := by
  rw [tr.ending,Trace.after]
  cases tr.cmd q with
  | inl _ => rfl
  | inr u => exact Head.LocalName.Hot.counter (tr.certified q).valid x u

structure LocalUpdate (q : Fin Q) (x : Fin M) (f : Fields (Fin M)) : Prop where
  next : threshold (tr.base (q.val+1)).state x =
    nextOwn x (own tr q x) (Home.cache tr q.val x).tally.size f
  names : D1Paid.received (tr.base (q.val+1)).state x =
    insert f.name (D1Paid.received (tr.idx q).state x)

theorem one {f : Fields (Fin M)}
    (inbox : (tr.base (q.val+1)).state.hist.inbox x =
      insert i ((tr.idx q).state.hist.inbox x))
    (out : i ∉ (tr.idx q).state.hist.inbox x)
    (ready : (tr.base (q.val+1)).state.hist.dag.past i ⊆ (tr.idx q).state.hist.inbox x)
    (idx : (tr.base (q.val+1)).state.index f.name.1 f.name.2 = some i)
    (pkt : f.packet = Permit.packet (tr.base (q.val+1)).state.hist i) :
    LocalUpdate tr q x f := by
  have inc := tr.log_inc q
  have ok := (tr.certified q).valid
  have sub := (tr.idx q).state.hist.sub x
  have hc := inc.hist.closed sub ((tr.idx q).state.hist.localClosed x)
  have tall := ((Home.atRound tr q).fits x).tally
  have width : f.structural = (Permit.packet (tr.base (q.val+1)).state.hist i).width :=
    congrArg Permit.Packet.width pkt
  constructor
  · rw [threshold,inbox,Threshold.tau_insert hc out ready,Threshold.tau_stable inc.hist sub]
    have size := congrArg Finset.card (inc.hist.structure_eq sub)
    rw [tall,nextOwn,width,pkt]
    simp only [Permit.packet,Permit.issue,Permit.totals,Threshold.size,size,own]
    rfl
  · obtain ⟨_,address⟩ := (Head.LocalName.address_iff (tr.sound _ q.isLt).valid).mp idx
    rw [D1Paid.received,inbox,Finset.image_insert,address,D1Paid.received]
    congr 1
    exact Finset.image_congr fun j hj ↦ Head.LocalName.address_stable ok inc (sub hj)

theorem posted (pub : tr.Posted q e) :
    LocalUpdate tr q e.author (fields tr q e) := by
  obtain ⟨idx,pkt⟩ := Home.sent tr (Index.event_iff.mp pub)
    (Nat.lt_succ_self q.val) q.isLt
  have eq : (tr.base (q.val+1)).state.hist = (tr.idx q).state.hist.publish e :=
    D1Wire.Meta.history_eq tr pub
  refine one tr (i := (tr.idx q).state.hist.rank) ?_ ?_ ?_ idx ((packet tr q e).trans pkt)
  · rw [eq,History.publish_inbox]
  · exact fun h ↦ (tr.idx q).state.hist.fresh ((tr.idx q).state.hist.sub _ h)
  rw [eq,History.publish_past]

theorem arrived (src : Home.Origin tr q.val i b r e)
    (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (full : Home.Ordinary tr q x i) :
    LocalUpdate tr q x (fields tr b e) := by
  have old : (tr.idx q).state.index e.author (Home.address tr b e) = some i := by
    rw [tr.old]
    exact src.index
  have inc := tr.log_inc q
  have idx := inc.index old
  have known := (Ledger.index_sound old).1
  have pkt := (packet tr b e).trans (Home.at_packet tr src)
  have final := pkt.trans (Permit.packet_stable inc.hist known).symm
  have past := inc.hist.past i known
  obtain ⟨_,_,_,_,cmd,_,out⟩ := Home.receive_source tr hit
  rw [cmd,Index.plan] at hit
  refine one tr (i := i) ?_ out ?_ idx final
  · rw [Home.after_request tr cmd,(Ledger.receive_origin hit).2.2.2.2.2]
    exact Permit.merged_insert full
  rw [past]
  exact full

end Proofs.BeeKEM.Variants.C1.Stamp
