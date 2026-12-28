module

public import Proofs.BeeKEM.Security.GeneralLevelSources
public import Proofs.BeeKEM.Security.GeneralPathArchive

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {t : Tree U P} {u : U}
  {j d c : Nat} {p : P.PK} {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {all : View} {τ : Tape P}

namespace Sibling

private theorem resolved {issued : Nat → P.PK → Prop} (unique : t.Unique)
    (pf : t.Perfect) (lev : Levels issued t) (mem : p ∈ t.resolve) :
    (∃ x, t.key x = some p) ∨ (Stored p t ∧ ∃ d ≤ t.depth, 0 < d ∧ issued d p) := by
  induction t with
  | leaf x k =>
    obtain rfl := List.mem_singleton.mp mem
    exact .inl ⟨x, by simp [Tree.key]⟩
  | node a b vs ia ib =>
    have sub (h : p ∈ a.resolve ++ b.resolve) :
        (∃ x, (a.node b vs).key x = some p) ∨
          (Stored p (a.node b vs) ∧ ∃ d ≤ a.depth+1, 0 < d ∧ issued d p) := by
      rcases List.mem_append.mp h with ha | hb
      · rcases ia unique.1 pf.1 lev.1 ha with ⟨x, hx⟩ | ⟨old, d, le, rest⟩
        · exact .inl ⟨x, by simp [Tree.key, hx]⟩
        · exact .inr ⟨.inr (.inl old), d, Nat.le_succ_of_le le, rest⟩
      · rcases ib unique.2.1 pf.2.1 lev.2.1 hb with ⟨x, hx⟩ | ⟨old, d, le, rest⟩
        · have noneLeft := (unique.2.2 x).resolve_right (by simp [hx])
          exact .inl ⟨x, by simp [Tree.key, noneLeft, hx]⟩
        · rw [← pf.2.2] at le
          exact .inr ⟨.inr (.inr old), d, Nat.le_succ_of_le le, rest⟩
    match vs with
    | [] | _ :: _ :: _ => exact sub mem
    | [v] =>
      obtain rfl := List.mem_singleton.mp mem
      exact .inr ⟨.inl ⟨v, List.mem_singleton_self _, rfl⟩, _, le_rfl, Nat.succ_pos _,
        lev.2.2 v (List.mem_singleton_self _)⟩
  | _ => contradiction

theorem key (unique : t.Unique) {x : U} (key : (siblingAt t u j).key x = some p) :
    x ≠ u ∧ t.key x = some p := by
  induction t with
  | node a b vs ia ib =>
    have right (ne : x ≠ u) (hb : b.key x = some p) :
        x ≠ u ∧ (a.node b vs).key x = some p := by
      have noneLeft := (unique.2.2 x).resolve_right (by simp [hb])
      exact ⟨ne, by simp [Tree.key, noneLeft, hb]⟩
    rw [siblingAt] at key
    split_ifs at key with absent _ _
    · exact ⟨fun eq ↦ by subst x; rw [absent] at key; contradiction, by simp [Tree.key, key]⟩
    · exact And.elim right (ib unique.2.1 key)
    · refine right ?_ key
      intro eq
      subst x
      rw [(unique.2.2 u).resolve_left absent] at key
      contradiction
    · obtain ⟨ne, ha⟩ := ia unique.1 key
      exact ⟨ne, by simp [Tree.key, ha]⟩
  | _ => contradiction

theorem below (hp : Stored p (siblingAt t u j)) : BelowRoot p t := by
  induction t with
  | node a b vs ia ib =>
    rw [siblingAt] at hp
    split_ifs at hp
    · exact .inl hp
    · exact .inr (ib hp).stored
    · exact .inr hp
    · exact .inl (ia hp).stored
  | _ => contradiction

theorem located {issued : Nat → P.PK → Prop} (unique : t.Unique)
    (pf : t.Perfect) (lev : Levels issued t) (lt : j < t.depth)
    (mem : p ∈ (siblingAt t u j).resolve) :
    (∃ x, x ≠ u ∧ t.key x = some p) ∨ (BelowRoot p t ∧ ∃ d ≤ j, 0 < d ∧ issued d p) := by
  have uniq : (siblingAt t u j).Unique := by
    clear pf lev lt mem
    induction t with
    | node a b vs ia ib =>
      rw [siblingAt]
      split_ifs
      · exact unique.1
      · exact ib unique.2.1
      · exact unique.2.1
      · exact ia unique.1
    | _ => trivial
  obtain ⟨perfect, depth⟩ := siblingAt_shape pf u lt
  rcases resolved uniq perfect (lev.sibling u j) mem with ⟨x, hx⟩ | ⟨old, src⟩
  · exact .inl ⟨x, key unique hx⟩
  · rw [depth] at src
    exact .inr ⟨below old, src⟩

end Sibling

def Slot.height (N : Network U P) : Slot U → Nat
  | .layer i d => (N.materialize (N.dag.past i)).depth - d
  | _ => 0

theorem pathSlot_height (u : U) (le : j ≤ (N.materialize (N.dag.past c)).depth) :
    Slot.height N (pathSlot u c (N.materialize (N.dag.past c)).depth j) = j := by
  unfold pathSlot
  split <;> simp only [Slot.height] <;> omega

def PeerInput (N : Network U P) (c : Nat) (u : U) (τ : Tape P) (j : Nat)
    (p : P.PK) (slot : Slot U) : Prop :=
  PeerOrigin N c u τ j p slot ∧ slot.height N ≤ j

theorem peer_input (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (lt : j < (N.materialize (N.dag.past c)).depth)
    (peer : p ∈ layerPeers (N.materialize (N.dag.past c)) u τ j) :
    ∃ src, PeerInput N c u τ j p src := by
  let t := N.materialize (N.dag.past c)
  have sub := closed c hi
  have hh : N.Honest K ops (N.dag.past c) := fun i hp ↦ honest i (sub hp)
  by_cases missing : (siblingAt t u j).resolve = []
  · have eq : p = τ.dummy (j + 1) := by
      simpa [layerPeers, Version.targets, missing] using
        (show p ∈ layerPeers t u τ j from peer)
    exact ⟨.spare c (j + 1), ⟨rfl, rfl, eq, missing⟩, Nat.zero_le _⟩
  have mem : p ∈ (siblingAt t u j).resolve := by
    simpa [layerPeers, Version.targets, missing] using
      (show p ∈ layerPeers t u τ j from peer)
  rcases Sibling.located (materialize_indexed honest sub).unique
      (materialize_fits _ _).perfect (materialize_levels hh) lt mem with
      ⟨x, ne, key⟩ | ⟨old, d, le, pos, level⟩
  · obtain ⟨n, current⟩ := CurrentIndex.of_leaf (N.dag.past_closed c) hh key
    exact ⟨.person x n, ⟨ne, key, current⟩, Nat.zero_le _⟩
  · rcases level with ⟨rfl, _⟩ | ⟨i, hp, y, σ, up, bound, rfl⟩
    · contradiction
    · have src := issued_pathSlot hh hp up bound
      rw [pathSlot, ite_eq_right pos.ne'] at src
      exact ⟨.layer i ((N.materialize (N.dag.past i)).depth - d), ⟨hp, src.2, old⟩, by
        rw [Slot.height]; omega⟩

end Proofs.BeeKEM.Security
