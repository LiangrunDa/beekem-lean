module

public import Proofs.BeeKEM.Security.GeneralRosterStored

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Roster

variable {U : Type} [DecidableEq U] {P : Suite} {g : DAG} {qs : List (Query U)}
  {y : Sample U P} {c i j : Nat} {u b : U} {p : P.PK} {τ : Tape P}

def Tracked (N : Network U P) (g : DAG) (qs : List (Query U)) (c : Nat) (u : U) :
    Slot U → Prop
  | .person x n => source g qs c x = some (Archive.entry N n)
  | .layer e _ => ∃ x, x ≠ u ∧ LastUpdate N (N.dag.past c) x e ∧
      source g qs c x = some (some e)
  | .spare .. => True

theorem Aligned.last (log : Aligned y g qs) (hc : c ∈ y.seen)
    (last : LastUpdate y.net (authors y.net (y.net.dag.past c) (stamp g qs c)) b i) :
    LastUpdate y.net (y.net.dag.past c) b i ∧ source g qs c b = some (some i) := by
  obtain ⟨mem, rot, tag⟩ := last_iff.mp last
  refine ⟨⟨mem, rot, fun j hj turn ↦
    Nat.le_of_succ_le_succ (log.latest hc b _ tag j hj turn)⟩, ?_⟩
  have issued := issued_succ_iff.mpr ⟨mem, .inr rot⟩
  rw [source, tag, Option.map_some, log.entry_eq issued (y.closed _ hc)]
  cases eq : y.net.msg i <;> simp [eq, Message.Rotates, Archive.entry, Network.isUpdate] at rot ⊢

theorem Aligned.peer (log : Aligned y g qs) (hc : c ∈ y.seen)
    (peer : p ∈ layerPeers (y.net.materialize (y.net.dag.past c)) u τ j) :
    ∃ src, PeerOrigin y.net c u τ j p src ∧ Tracked y.net g qs c u src := by
  let t := y.net.materialize (y.net.dag.past c)
  by_cases missing : (siblingAt t u j).resolve = []
  · have eq : p = τ.dummy (j + 1) := by
      simpa [layerPeers, Version.targets, missing] using
        (show p ∈ layerPeers t u τ j from peer)
    exact ⟨.spare c (j + 1), ⟨rfl, rfl, eq, missing⟩, trivial⟩
  have mem : p ∈ (siblingAt t u j).resolve := by
    simpa [layerPeers, Version.targets, missing] using
      (show p ∈ layerPeers t u τ j from peer)
  have uniq := (materialize_indexed y.honest (y.closed _ hc)).unique
  obtain ⟨cur, it⟩ := (log.tagged hc).current.sibling uniq u j
  obtain ⟨x, q, key, alt⟩ := cur.resolved it mem
  obtain ⟨ne, leaf⟩ := Sibling.key uniq key
  rcases alt with rfl | ⟨stored, i, last, d, layer⟩
  · obtain ⟨idx, pos, tag⟩ := log.current_index hc leaf
    exact ⟨.person x idx, ⟨ne, leaf, pos⟩, tag⟩
  · obtain ⟨actual, tag⟩ := log.last hc last
    exact ⟨.layer i d, ⟨actual.1, layer, Sibling.below stored⟩, x, ne, actual, tag⟩

end Proofs.BeeKEM.Security.Live.Roster
