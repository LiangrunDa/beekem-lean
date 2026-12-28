module

public import Proofs.BeeKEM.Security.GeneralDependency

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {all s : View} {u : U} {τ : Tape P} {p q : P.PK}
  {a b : Slot U} {i j c d h : Nat}

theorem Dependency.restrict (edge : Dependency N ops all a b) (hb : IssuedAt N ops s q b) :
    Dependency N ops s a b := by
  obtain ⟨i, _, u, σ, up, j, lt, rfl, input⟩ := edge
  rw [pathSlot, ite_eq_right (Nat.succ_ne_zero _)] at hb
  exact ⟨i, hb.1, u, σ, up, j, lt, rfl, input⟩

theorem Ancestor.restrict (path : Ancestor N ops all a b)
    (closed : N.dag.Closed s) (honest : N.Honest K ops s)
    (hb : IssuedAt N ops s q b) : Ancestor N ops s a b := by
  induction path generalizing q with
  | refl => exact .refl
  | tail _ edge ih =>
    have e := Dependency.restrict edge hb
    obtain ⟨_, _, src, _⟩ := e.recipient closed honest
    exact (ih src).tail e

theorem Ancestor.causal (path : Ancestor N ops all a (.layer c 0))
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (up : ops c = .update u τ) :
    ∃ p, IssuedAt N ops (N.dag.atEvent c) p a ∧
      Route (broadcasts N (N.dag.atEvent c)) p (τ.key (N.materialize (N.dag.past c)).depth) := by
  have sub := N.dag.event_subset closed hi
  have cc := N.dag.event_closed c
  have hh : N.Honest K ops (N.dag.atEvent c) := fun i mem ↦ honest i (sub mem)
  have issued : IssuedAt N ops (N.dag.atEvent c)
      (τ.key (N.materialize (N.dag.past c)).depth) (.layer c 0) :=
    ⟨Finset.mem_insert_self .., (head_layer hi honest up).1⟩
  exact (path.restrict cc hh issued).route cc hh issued

theorem Layer.issuer (layer : Layer N i d p) (honest : N.Honest K ops all)
    (hi : i ∈ all) :
    ∃ x σ, ops i = .update x σ ∧
      let depth := (N.materialize (N.dag.past i)).depth
      d < depth ∧ p = σ.key (depth - d) := by
  have length : d < (N.msg i).versions.length := by
    obtain ⟨v, hv, _⟩ := layer
    exact (List.getElem?_eq_some_iff.mp hv).choose
  rw [(honest i hi).2] at length
  cases eq : ops i with
  | update x σ =>
    rw [eq, Action.send, Message.versions,
      Tree.plan_length (materialize_fits _ _).perfect] at length
    refine ⟨x, σ, rfl, length, ?_⟩
    have issued := issued_pathSlot honest hi eq (Nat.sub_le _ d)
    rw [pathSlot, ite_eq_right (Nat.sub_pos_of_lt length).ne',
      Nat.sub_sub_self length.le] at issued
    exact (issued.value ⟨hi, layer⟩).symm
  | _ => simp [eq, Action.send, Message.versions] at length

theorem Ancestor.expand (path : Ancestor N ops all (.layer i d) (.layer c 0))
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (up : ops c = .update u τ) :
    i ∈ N.dag.atEvent c ∧
    ∃ x σ, ops i = .update x σ ∧
      let t := N.materialize (N.dag.past i)
      ∃ j < t.depth, j + 1 = t.depth - d ∧
        Ancestor N ops all (pathSlot x i t.depth j) (.layer c 0) ∧
        ∀ r ∈ layerPeers t x σ j,
          ∃ src, PeerInput N i x σ j r src ∧ Ancestor N ops all src (.layer c 0) := by
  obtain ⟨_, ⟨mem, layer⟩, _⟩ := path.causal closed honest hi up
  have present := N.dag.event_subset closed hi mem
  obtain ⟨x, σ, row, lt, _⟩ := layer.issuer honest present
  let t := N.materialize (N.dag.past i)
  let j := t.depth - d - 1
  have bound : j < t.depth := by unfold j t; omega
  have eq : j + 1 = t.depth - d := by unfold j t; omega
  have slot : Slot.layer (U := U) i d = pathSlot x i t.depth (j+1) := by
    rw [pathSlot, ite_eq_right (Nat.succ_ne_zero _), eq, Nat.sub_sub_self lt.le]
  refine ⟨mem, x, σ, row, j, bound, eq, Relation.ReflTransGen.head
    ⟨i, present, x, σ, row, j, bound, slot, .inl rfl⟩ path, ?_⟩
  intro r hr
  obtain ⟨a, src⟩ := peer_input closed honest present bound hr
  exact ⟨a, src, Relation.ReflTransGen.head
    ⟨i, present, x, σ, row, j, bound, slot, .inr ⟨r, hr, src⟩⟩ path⟩

theorem Ancestor.no_other_root (path : Ancestor N ops all (.layer i 0) (.layer c 0))
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (up : ops c = .update u τ)
    (height : SenderHeight N ops (N.dag.past c)) : i = c := by
  by_contra ne
  obtain ⟨mem, x, σ, row, _⟩ := path.expand closed honest hi up
  have before := (Finset.mem_insert.mp mem).resolve_left ne
  have lt := path.shorter (fun he ↦ ne (Slot.layer.inj he).1)
  simp only [Slot.height, Nat.sub_zero] at lt
  exact lt.not_ge (height i before x σ row)

theorem Ancestor.nonroot (path : Ancestor N ops all (.layer i d) (.layer c 0))
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (up : ops c = .update u τ)
    (fixed : ∀ e ∈ all, ∀ x σ, ops e = .update x σ →
      (N.materialize (N.dag.past e)).depth = h) (ne : i ≠ c) :
    i ∈ N.dag.past c ∧ i < c ∧ 0 < d ∧ d < h := by
  obtain ⟨mem, x, σ, row, j, _, eq, _⟩ := path.expand closed honest hi up
  have before := (Finset.mem_insert.mp mem).resolve_left ne
  have shorter := path.shorter (fun he ↦ ne (Slot.layer.inj he).1)
  have old := fixed i (closed _ hi before) x σ row
  have now := fixed c hi u τ up
  rw [Slot.height, Slot.height, old, now] at shorter
  exact ⟨before, N.dag.ranked before, by omega, by omega⟩

end Proofs.BeeKEM.Security
