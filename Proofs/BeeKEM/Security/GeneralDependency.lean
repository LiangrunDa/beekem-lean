module

public import Proofs.BeeKEM.Security.GeneralLayerDependency

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {all : View} {u : U} {τ : Tape P} {p q : P.PK}
  {a b : Slot U} {i j c : Nat}

def Dependency (N : Network U P) (ops : Nat → Action U P) (all : View)
    (a b : Slot U) : Prop :=
  ∃ i ∈ all, ∃ u τ, ops i = .update u τ ∧
    let t := N.materialize (N.dag.past i)
    ∃ j < t.depth, b = pathSlot u i t.depth (j+1) ∧
      (a = pathSlot u i t.depth j ∨
        ∃ p ∈ layerPeers t u τ j, PeerInput N i u τ j p a)

abbrev Ancestor (N : Network U P) (ops : Nat → Action U P) (all : View) :=
  Relation.ReflTransGen (Dependency N ops all)

theorem Dependency.height (edge : Dependency N ops all a b) : a.height N < b.height N := by
  obtain ⟨i, _, u, _, _, j, lt, rfl, src⟩ := edge
  rw [pathSlot_height _ lt]
  rcases src with rfl | ⟨_, _, _, le⟩
  · rw [pathSlot_height _ lt.le]; exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_le le

theorem Ancestor.height (path : Ancestor N ops all a b) : a.height N ≤ b.height N := by
  induction path with
  | refl => exact le_rfl
  | tail _ edge ih => exact ih.trans edge.height.le

theorem Ancestor.shorter (path : Ancestor N ops all a b) (ne : a ≠ b) :
    a.height N < b.height N := by
  rcases path.cases_head with rfl | ⟨_, edge, rest⟩
  · contradiction
  · exact edge.height.trans_le (Ancestor.height rest)

theorem Dependency.recipient (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (edge : Dependency N ops all a b) :
    ∃ p q, IssuedAt N ops all p a ∧ IssuedAt N ops all q b ∧ Edge (broadcasts N all) p q := by
  obtain ⟨i, hi, u, τ, up, j, lt, rfl, src⟩ := edge
  let t := N.materialize (N.dag.past i)
  have input : ∃ p, IssuedAt N ops all p a ∧
      (p = τ.key j ∨ p ∈ layerPeers t u τ j) := by
    rcases src with rfl | ⟨p, hp, origin, _⟩
    · exact ⟨_, issued_pathSlot honest hi up lt.le, .inl rfl⟩
    · exact ⟨p, origin.issued closed hi up lt, .inr hp⟩
  obtain ⟨p, issued, mem⟩ := input
  let v := Version.wrap (τ.key j) (K.sk (τ.key j)) (τ.key (j+1))
    (K.sk (τ.key (j+1))) (layerPeers t u τ j) (τ.coins (j+1))
  refine ⟨p, _, issued, issued_pathSlot honest hi up lt, v,
    mem_broadcasts.mpr ⟨i, hi, ?_⟩, ?_, rfl⟩
  · rw [(honest i hi).2, up, Action.send, Message.versions]
    exact List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨j,
      plan_layer (materialize_fits _ _).perfect K u τ lt⟩)
  · simpa [v, Version.wrap, Version.recipients, Function.comp_def] using mem

theorem Ancestor.route (path : Ancestor N ops all a b)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (dest : IssuedAt N ops all q b) :
    ∃ p, IssuedAt N ops all p a ∧ Route (broadcasts N all) p q := by
  induction path generalizing q with
  | refl => exact ⟨q, dest, .refl⟩
  | tail _ edge ih =>
    obtain ⟨mid, _, src, last, mem⟩ := Dependency.recipient closed honest edge
    obtain rfl := last.value dest
    obtain ⟨p, issued, path⟩ := ih src
    exact ⟨p, issued, path.tail mem⟩

theorem Ancestor.to_root (path : Ancestor N ops all a (.layer c 0))
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (up : ops c = .update u τ) :
    ∃ p, IssuedAt N ops all p a ∧
      Route (broadcasts N all) p (τ.key (N.materialize (N.dag.past c)).depth) :=
  path.route closed honest ⟨hi, (head_layer hi honest up).1⟩

theorem Ancestor.focus (honest : N.Honest K ops all)
    (hi : c ∈ all) (up : ops c = .update u τ)
    (le : j ≤ (N.materialize (N.dag.past c)).depth) :
    Ancestor N ops all (pathSlot u c (N.materialize (N.dag.past c)).depth j) (.layer c 0) := by
  obtain ⟨v, he, _⟩ := (head_layer hi honest up).1
  have pos := (List.getElem?_eq_some_iff.mp he).choose
  rw [(honest c hi).2, up, Action.send, Message.versions,
    Tree.plan_length (materialize_fits _ _).perfect] at pos
  induction le using Nat.decreasingInduction with
  | self =>
    rw [pathSlot, ite_eq_right pos.ne', Nat.sub_self]
  | of_succ j lt ih =>
    exact Relation.ReflTransGen.head ⟨c, hi, u, τ, up, j, lt,
      rfl, .inl rfl⟩ ih

theorem Ancestor.peer (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (up : ops c = .update u τ)
    (lt : j < (N.materialize (N.dag.past c)).depth)
    (mem : p ∈ layerPeers (N.materialize (N.dag.past c)) u τ j) :
    ∃ a, PeerInput N c u τ j p a ∧ Ancestor N ops all a (.layer c 0) := by
  obtain ⟨a, src⟩ := peer_input closed honest hi lt mem
  exact ⟨a, src, Relation.ReflTransGen.head ⟨c, hi, u, τ, up, j, lt, rfl,
    .inr ⟨p, mem, src⟩⟩ (Ancestor.focus honest hi up lt)⟩

end Proofs.BeeKEM.Security
