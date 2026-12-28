module

public import Proofs.BeeKEM.Security.GeneralAncestors
public import Proofs.BeeKEM.Security.GeneralSeriesIndices

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {t l r : Tree U P} {w : List (Version P)}
  {u : U} {p : P.PK} {j : Nat}

namespace Sibling

private theorem left (h : (∃ x, x ≠ u ∧ l.key x = some p) ∨ Stored p l) :
    (∃ x, x ≠ u ∧ (l.node r w).key x = some p) ∨ BelowRoot p (l.node r w) := by
  rcases h with ⟨x, other, key⟩ | sub
  · exact .inl ⟨x, other, by simp [Tree.key, key]⟩
  · exact .inr (.inl sub)

private theorem right (apart : l.Apart r) (h : (∃ x, x ≠ u ∧ r.key x = some p) ∨ Stored p r) :
    (∃ x, x ≠ u ∧ (l.node r w).key x = some p) ∨ BelowRoot p (l.node r w) := by
  rcases h with ⟨x, other, key⟩ | sub
  · have noneLeft := (apart x).resolve_right (by simp [key])
    exact .inl ⟨x, other, by simp [Tree.key, noneLeft, key]⟩
  · exact .inr (.inr sub)

private theorem outside (unique : t.Unique) (absent : t.key u = none) (hp : p ∈ t.resolve) :
    (∃ x, x ≠ u ∧ t.key x = some p) ∨ Stored p t := by
  induction t with
  | leaf x k =>
    obtain rfl := List.mem_singleton.mp hp
    exact .inl ⟨x, fun h ↦ by subst u; simp [Tree.key] at absent, by simp [Tree.key]⟩
  | node a b vs ia ib =>
    have miss := Tree.none_children absent
    have sub (hm : p ∈ a.resolve ++ b.resolve) :
        (∃ x, x ≠ u ∧ (a.node b vs).key x = some p) ∨ BelowRoot p (a.node b vs) := by
      rcases List.mem_append.mp hm with ha | hb
      · exact left (ia unique.1 miss.1 ha)
      · exact right unique.2.2 (ib unique.2.1 miss.2 hb)
    match vs with
    | [v] => exact .inr (.inl ⟨v, List.mem_singleton_self _, (List.mem_singleton.mp hp).symm⟩)
    | [] | _ :: _ :: _ => exact (sub hp).imp_right BelowRoot.stored
  | _ => contradiction

theorem source (unique : t.Unique) (hp : p ∈ (siblingAt t u j).resolve) :
    (∃ x, x ≠ u ∧ t.key x = some p) ∨ BelowRoot p t := by
  induction t with
  | node a b vs ia ib =>
    rw [siblingAt] at hp
    split_ifs at hp with absent _ _
    · exact left (outside unique.1 absent hp)
    · exact right unique.2.2 ((ib unique.2.1 hp).imp_right BelowRoot.stored)
    · exact right unique.2.2 (outside unique.2.1 ((unique.2.2 u).resolve_left absent) hp)
    · exact left ((ia unique.1 hp).imp_right BelowRoot.stored)
  | _ => contradiction

end Sibling

def pathSlot (u : U) (c depth j : Nat) : Slot U :=
  if j = 0 then .person u (c + 1) else .layer c (depth - j)

def PeerOrigin (N : Network U P) (c : Nat) (u : U) (τ : Tape P) (j : Nat)
    (p : P.PK) : Slot U → Prop
  | .person x idx => x ≠ u ∧ (N.materialize (N.dag.past c)).key x = some p ∧
      CurrentIndex N (N.dag.past c) x p idx
  | .layer i d => i ∈ N.dag.past c ∧ Layer N i d p ∧
      BelowRoot p (N.materialize (N.dag.past c))
  | .spare i d => i = c ∧ d = j + 1 ∧ p = τ.dummy d ∧
      (siblingAt (N.materialize (N.dag.past c)) u j).resolve = []

def PathOrigin (N : Network U P) (c : Nat) (u : U) (τ : Tape P) (p : P.PK) (a : Slot U) : Prop :=
  let t := N.materialize (N.dag.past c)
  (∃ j ≤ t.depth, p = τ.key j ∧ a = pathSlot u c t.depth j) ∨
    (∃ j < t.depth, p ∈ layerPeers t u τ j ∧ PeerOrigin N c u τ j p a)

variable {N : Network U P} {K : Keys P} {ops : Nat → Action U P} {all : View}
  {c : Nat} {τ : Tape P} {a : Slot U}

theorem peer_origin (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (peer : p ∈ layerPeers (N.materialize (N.dag.past c)) u τ j) :
    ∃ src, PeerOrigin N c u τ j p src := by
  let t := N.materialize (N.dag.past c)
  have sub := closed c hi
  by_cases missing : (siblingAt t u j).resolve = []
  · have eq : p = τ.dummy (j + 1) := by
      simpa [layerPeers, Version.targets, missing] using
        (show p ∈ layerPeers t u τ j from peer)
    exact ⟨.spare c (j + 1), rfl, rfl, eq, missing⟩
  have mem : p ∈ (siblingAt t u j).resolve := by
    simpa [layerPeers, Version.targets, missing] using
      (show p ∈ layerPeers t u τ j from peer)
  rcases Sibling.source (materialize_indexed honest sub).unique mem with ⟨x, ne, key⟩ | below
  · obtain ⟨n, current⟩ := CurrentIndex.of_leaf (N.dag.past_closed c)
      (fun i hp ↦ honest i (sub hp)) key
    exact ⟨.person x n, ne, key, current⟩
  · have source := (materialize_provenance (N := N)
      (Finset.Subset.refl (N.dag.past c))).stored below.stored
    obtain ⟨i, hp, d, layer⟩ := internal_iff.mp source
    exact ⟨.layer i d, hp, layer, below⟩

theorem PeerOrigin.issued (src : PeerOrigin N c u τ j p a) (closed : N.dag.Closed all)
    (hi : c ∈ all) (up : ops c = .update u τ)
    (lt : j < (N.materialize (N.dag.past c)).depth) :
    IssuedAt N ops all p a := by
  cases a with
  | person x n =>
    obtain ⟨_, _, current⟩ := src
    exact ⟨issued_subset N _ (closed _ hi) current.issued, current.key⟩
  | layer i d => exact ⟨closed _ hi src.1, src.2.1⟩
  | spare i d =>
    obtain ⟨rfl, rfl, eq, _⟩ := src
    exact ⟨hi, u, τ, up, Nat.succ_pos _, lt, eq.symm⟩

theorem issued_pathSlot (honest : N.Honest K ops all)
    (hi : c ∈ all) (up : ops c = .update u τ)
    (le : j ≤ (N.materialize (N.dag.past c)).depth) :
    IssuedAt N ops all (τ.key j) (pathSlot u c (N.materialize (N.dag.past c)).depth j) := by
  let t := N.materialize (N.dag.past c)
  have msg := (honest c hi).2
  rw [up, Action.send] at msg
  cases j with
  | zero =>
    have key : N.personal u (c + 1) = some (τ.key 0) := by
      simp [Network.personal, msg, Message.fresh, Tree.plan_personal]
    exact ⟨issued_succ_iff.mpr ⟨hi, .inr (by rw [msg]; rfl)⟩, key⟩
  | succ j =>
    have pf := (materialize_fits N (N.dag.past c)).perfect
    have layer := plan_layer pf K u τ (j := j) le
    rw [List.getElem?_reverse (by rw [Tree.plan_length pf]; exact le), Tree.plan_length pf] at layer
    rw [pathSlot, ite_eq_right (Nat.succ_ne_zero _)]
    refine ⟨hi, Version.wrap (τ.key j) (K.sk (τ.key j)) (τ.key (j+1))
      (K.sk (τ.key (j+1))) (layerPeers t u τ j) (τ.coins (j+1)), ?_, rfl⟩
    rw [msg, Message.versions, show t.depth - (j+1) = t.depth - 1 - j by omega]
    exact layer

theorem PathOrigin.issued (src : PathOrigin N c u τ p a) (closed : N.dag.Closed all)
    (honest : N.Honest K ops all) (hi : c ∈ all) (up : ops c = .update u τ) :
    IssuedAt N ops all p a := by
  rcases src with ⟨j, le, rfl, rfl⟩ | ⟨j, lt, _, peer⟩
  · exact issued_pathSlot honest hi up le
  · exact peer.issued closed hi up lt

end Proofs.BeeKEM.Security
