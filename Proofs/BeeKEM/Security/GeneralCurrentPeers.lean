module

public import Proofs.BeeKEM.Security.GeneralCurrentReplay

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P} {s all : View}
  {c j : Nat} {t : Tree U P} {K : Keys P} {ops : Nat → Action U P}
  {p : P.PK} {τ : Tape P} {u : U}

namespace CurrentVersions

theorem resolved (current : CurrentVersions N s t) (unique : t.Unique) (mem : p ∈ t.resolve) :
    ∃ x q, t.key x = some q ∧ (p = q ∨ (Stored p t ∧ ∃ i, LastUpdate N s x i ∧
      ∃ d, Layer N i d p)) := by
  induction t with
  | leaf x k =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨x, p, by simp [Tree.key], .inl rfl⟩
  | node a b vs ia ib =>
    have sub (hm : p ∈ a.resolve ++ b.resolve) :
        ∃ x q, (a.node b vs).key x = some q ∧ (p = q ∨
          (Stored p (a.node b vs) ∧ ∃ i, LastUpdate N s x i ∧ ∃ d, Layer N i d p)) := by
      rcases List.mem_append.mp hm with ha | hb
      · obtain ⟨x, q, key, alt⟩ := ia current.1 unique.1 ha
        refine ⟨x, q, by simp [Tree.key, key], alt.imp_right ?_⟩
        exact fun h ↦ ⟨.inr (.inl h.1), h.2⟩
      · obtain ⟨x, q, key, alt⟩ := ib current.2.1 unique.2.1 hb
        have miss := (unique.2.2 x).resolve_right (by simp [key])
        refine ⟨x, q, by simp [Tree.key, miss, key], alt.imp_right ?_⟩
        exact fun h ↦ ⟨.inr (.inr h.1), h.2⟩
    match vs with
    | [] | _ :: _ :: _ => exact sub mem
    | [v] =>
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨x, ne, i, last, issued⟩ := current.2.2 v rfl
      obtain ⟨q, key⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr ne)
      obtain ⟨d, pos⟩ := List.mem_iff_getElem?.mp issued
      exact ⟨x, q, key, .inr ⟨.inl ⟨v, List.mem_singleton_self _, rfl⟩,
        i, last, d, v, pos, rfl⟩⟩
  | _ => contradiction

theorem sibling (current : CurrentVersions N s t) (unique : t.Unique) (u : U) (j : Nat) :
    CurrentVersions N s (siblingAt t u j) ∧ (siblingAt t u j).Unique := by
  induction t with
  | node a b vs ia ib =>
    rw [siblingAt]
    split_ifs
    · exact ⟨current.1, unique.1⟩
    · exact ib current.2.1 unique.2.1
    · exact ⟨current.2.1, unique.2.1⟩
    · exact ia current.1 unique.1
  | _ => exact ⟨by trivial, by trivial⟩

end CurrentVersions

def LatestPeer (N : Network U P) (s : View) (u : U) : Slot U → Prop
  | .layer i _ => ∃ x, x ≠ u ∧ (N.materialize s).Member x ∧ LastUpdate N s x i
  | _ => True

theorem current_peer (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (peer : p ∈ layerPeers (N.materialize (N.dag.past c)) u τ j) :
    ∃ src, PeerOrigin N c u τ j p src ∧ LatestPeer N (N.dag.past c) u src := by
  let t := N.materialize (N.dag.past c)
  have sub := closed c hi
  by_cases missing : (siblingAt t u j).resolve = []
  · have eq : p = τ.dummy (j + 1) := by
      simpa [layerPeers, Version.targets, missing] using
        (show p ∈ layerPeers t u τ j from peer)
    exact ⟨.spare c (j + 1), ⟨rfl, rfl, eq, missing⟩, trivial⟩
  have mem : p ∈ (siblingAt t u j).resolve := by
    simpa [layerPeers, Version.targets, missing] using
      (show p ∈ layerPeers t u τ j from peer)
  have uniq := (materialize_indexed honest sub).unique
  obtain ⟨cur, it⟩ := (materialize_current honest sub).sibling uniq u j
  obtain ⟨x, q, key, alt⟩ := cur.resolved it mem
  obtain ⟨ne, leaf⟩ := Sibling.key uniq key
  rcases alt with rfl | ⟨stored, i, last, d, layer⟩
  · obtain ⟨idx, pos⟩ := CurrentIndex.of_leaf (N.dag.past_closed c)
      (fun i hp ↦ honest i (sub hp)) leaf
    exact ⟨.person x idx, ⟨ne, leaf, pos⟩, trivial⟩
  · exact ⟨.layer i d, ⟨last.1, layer, Sibling.below stored⟩, x, ne, ⟨q, leaf⟩, last⟩

end Proofs.BeeKEM.Security
