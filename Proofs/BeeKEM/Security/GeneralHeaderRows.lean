module

public import Proofs.BeeKEM.Security.GeneralHeaderFaithful

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.HeaderLog

open Header

variable {L U : Type} [DecidableEq L] {P : Suite} {m q h op j : Nat}
  {g : DAG} {qs : List (Query (User m))} {v : BeeKEM.Sample (User m) P}
  {x : Draw P m q h} {hh : 0 < h} {z : Tags L m q h} {read : L → P.PK}
  {u : User m} {τ : Tape P} {p : L}

def rows (msg : Message U P) : List (List P.PK) :=
  msg.versions.reverse.map fun v ↦ v.boxes.map Prod.fst

def peerRows (z : Tags L m q h) (g : DAG) (qs : List (Query (User m))) (op : Nat) :
    List (List L) :=
  rows (replay z g qs (q+1) op)

theorem map_rows (f : P.PK → L) (msg : Message U P) :
    rows (message f msg) = (rows msg).map (List.map f) := by
  cases msg with
  | update =>
    simp only [rows, message, Message.versions, patch, ← List.map_reverse, List.map_map,
      Function.comp_def, version]
  | _ => rfl

namespace Matches

variable (matchLog : Matches hh x v g qs z read)
include matchLog

theorem peerRows_eq (mem : op ∈ v.seen) :
    (peerRows z g qs op).map (List.map read) = rows (v.net.msg op) := by
  have layers := congrArg rows (matchLog.message_eq mem)
  rw [map_rows, map_rows] at layers
  have mapId : List.map (id : P.PK → P.PK) = id := funext List.map_id
  simpa only [peerRows, mapId, List.map_id] using layers

theorem length (mem : op ∈ v.seen) (sent : v.ops op = .update u τ) :
    (peerRows z g qs op).length = (v.net.materialize (v.net.dag.past op)).depth := by
  have len := congrArg List.length (matchLog.peerRows_eq mem)
  simpa only [rows, (v.honest _ mem).2, sent, Action.send, Message.versions, List.length_map,
    List.length_reverse, Tree.plan_length (materialize_fits _ _).perfect] using len

theorem layer (mem : op ∈ v.seen) (sent : v.ops op = .update u τ)
    (lt : j < (v.net.materialize (v.net.dag.past op)).depth) :
    ∃ ps, (peerRows z g qs op)[j]? = some ps ∧
      ps.map read = layerPeers (v.net.materialize (v.net.dag.past op)) u τ j := by
  have index := congrArg (fun ps ↦ ps[j]?) (matchLog.peerRows_eq mem)
  simp only [rows, (v.honest _ mem).2, sent, Action.send, Message.versions, List.getElem?_map,
    plan_layer (materialize_fits _ _).perfect v.keys u τ lt, Option.map_some,
    Version.wrap, List.map_map, Function.comp_def, List.map_id_fun'] at index
  exact Option.map_eq_some_iff.mp index

theorem position {d : Nat} {ps : List L} (mem : op ∈ v.seen) (sent : v.ops op = .update u τ)
    (whereAt : (peerRows z g qs op)[j]? = some ps) (atPeer : ps[d]? = some p) :
    (layerPeers (v.net.materialize (v.net.dag.past op)) u τ j)[d]? = some (read p) := by
  have lt := (List.getElem?_eq_some_iff.mp whereAt).choose
  rw [matchLog.length mem sent] at lt
  obtain ⟨as, found, eq⟩ := matchLog.layer mem sent lt
  obtain rfl := Option.some.inj (whereAt.symm.trans found)
  rw [← eq, List.getElem?_map, atPeer, Option.map_some]

theorem origin {ps : List L} (mem : op ∈ v.seen) (sent : v.ops op = .update u τ)
    (whereAt : (peerRows z g qs op)[j]? = some ps) (atPeer : p ∈ ps) :
    ∃ src a, PeerOrigin v.net op u τ j (read p) src ∧
      Roster.Tracked v.net g qs op u src ∧ Origin.place q hh v.net src = some a ∧
      old (Repeated.slot q op) a ∧ z a = p := by
  have lt := (List.getElem?_eq_some_iff.mp whereAt).choose
  rw [matchLog.length mem sent] at lt
  obtain ⟨as, found, eq⟩ := matchLog.layer mem sent lt
  obtain rfl := Option.some.inj (whereAt.symm.trans found)
  have actual : read p ∈ layerPeers (v.net.materialize (v.net.dag.past op)) u τ j :=
    eq ▸ List.mem_map_of_mem atPeer
  obtain ⟨src, origin, tag⟩ := matchLog.log.peer mem actual
  obtain ⟨a, place, val⟩ := matchLog.allocated.lookup (origin.issued v.closed mem sent lt)
  exact ⟨src, a, origin, tag, place, matchLog.allocated.old_peer mem origin place,
    matchLog.inj ((matchLog.value a).trans val)⟩

theorem old_source {ps : List L} (mem : op ∈ v.seen) (sent : v.ops op = .update u τ)
    (whereAt : (peerRows z g qs op)[j]? = some ps) (atPeer : p ∈ ps) :
    ∃ a : Address m q h, old (Repeated.slot q op) a ∧ z a = p := by
  obtain ⟨_, a, _, _, _, eq⟩ := matchLog.origin mem sent whereAt atPeer
  exact ⟨a, eq⟩

end Matches
end Proofs.BeeKEM.Security.Live.Wide.HeaderLog
