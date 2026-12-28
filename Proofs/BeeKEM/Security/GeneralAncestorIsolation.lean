module

public import Proofs.BeeKEM.Security.GeneralClosure
public import Proofs.BeeKEM.Security.GeneralLiveEntries
public import Proofs.BeeKEM.Security.GeneralAccount

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {all s : View} {u x a : U} {τ : Tape P} {p q : P.PK}
  {idx k c ctr : Nat} {qs : List (Query U)} {t : Tree U P}

def Ancestor.Current (N : Network U P) (ops : Nat → Action U P) (all : View)
    (c : Nat) (x : U) : Prop :=
  ∀ idx p, Ancestor N ops all (.person x idx) (.layer c 0) →
    N.personal x idx = some p → (N.materialize (N.dag.atEvent c)).key x = some p

theorem Account.at_root (account : Account N all x t) (space : t.space = true)
    (root : t.root = some q) (own : HasPersonal N all x p)
    (route : Route (broadcasts N all) p q) : t.key x = some p := by
  cases t with
  | node l r w =>
    match w with
    | [v] =>
      obtain rfl := Option.some.inj root
      exact account.2.2 v rfl p own route
    | [] | _ :: _ :: _ => contradiction
  | _ => contradiction

theorem Account.current (account : Account N all x (N.materialize (N.dag.atEvent c)))
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (up : ops c = .update u τ) : Ancestor.Current N ops all c x := by
  intro idx p path pk
  obtain ⟨_, ⟨mem, actual⟩, route⟩ := path.to_root closed honest hi up
  obtain rfl := Option.some.inj (actual.symm.trans pk)
  exact account.at_root (materialize_space _ _) (head_layer hi honest up).2
    ⟨idx, mem, actual⟩ route

theorem Checked.current_of_separated (checked : Checked N all (N.materialize (N.dag.atEvent c)))
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : SeparatedKeys N ops all)
    (hi : c ∈ all) (up : ops c = .update u τ) : Ancestor.Current N ops all c x := by
  intro idx p path pk
  obtain ⟨_, ⟨mem, actual⟩, route⟩ := path.to_root closed honest hi up
  obtain rfl := Option.some.inj (actual.symm.trans pk)
  have index := materialize_indexed honest (N.dag.event_subset closed hi)
  exact index.path_key_of_separated fresh checked.origins ⟨idx, mem, actual⟩
    (by simp [Tree.resolve_of_root (head_layer hi honest up).2]) route

theorem Checked.current (checked : Checked N all (N.materialize (N.dag.atEvent c)))
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hi : c ∈ all) (up : ops c = .update u τ) : Ancestor.Current N ops all c x :=
  Checked.current_of_separated checked closed honest fresh.separated hi up

namespace Live.Archive

theorem Retained.off_current (held : Retained N s x k (entry N idx))
    (safe : BeePred N.dag k qs) (record : ArchiveRecord N all qs x s)
    (ready : PathReady N qs k c u) (closed : N.dag.Closed all)
    (honest : N.Honest K ops all) (hi : c ∈ all) (up : ops c = .update u τ)
    (hc : Query.challenge a ctr c ∈ qs)
    (leaf : (N.materialize (N.dag.atEvent c)).key x = some p)
    (current : CurrentIndex N (N.dag.atEvent c) x p idx) : False := by
  apply held.not_current safe record hc (N.dag.event_subset closed hi) current
  intro pos
  have msg := (honest c hi).2
  rw [up, Action.send] at msg
  by_cases eq : x = u
  · subst x
    exact .inl ⟨c, Finset.mem_insert_self .., by rw [msg]; rfl⟩
  · rw [Network.at_event, msg, Message.apply, Tree.key_install,
      ite_eq_right (fun h ↦ eq h.1)] at leaf
    exact (ready x eq ⟨p, leaf⟩ s record.logged pos).imp_left fun ⟨j, hj, rot⟩ ↦
      ⟨j, Finset.mem_insert_of_mem hj, rot⟩

theorem alternative (safe : BeePred N.dag k qs) (record : ArchiveRecord N all qs x s)
    (ready : PathReady N qs k c u) (closed : N.dag.Closed all)
    (honest : N.Honest K ops all) (hi : c ∈ all) (up : ops c = .update u τ)
    (hc : Query.challenge a ctr c ∈ qs) (current : Ancestor.Current N ops all c x)
    (path : Ancestor N ops all (.person x idx) (.layer c 0))
    (key : N.personal x idx = some p) :
    ∃ j, CurrentIndex N (N.dag.atEvent c) x p j ∧ ¬ Retained N s x k (entry N j) := by
  have leaf := current idx p path key
  have sub := N.dag.event_subset closed hi
  obtain ⟨j, src⟩ := CurrentIndex.of_leaf (N.dag.event_closed _)
    (fun i mem ↦ honest i (sub mem)) leaf
  exact ⟨j, src, fun held ↦ held.off_current safe record ready closed honest hi up hc leaf src⟩

def UniqueEntry (N : Network U P) (s : View) (x : U) : Prop :=
  ∀ i ∈ N.issued s x, ∀ j ∈ N.issued s x,
    N.personal x i = N.personal x j → entry N i = entry N j

theorem UniqueEntry.of_fresh (fresh : Fresh N ops all) (sub : s ⊆ all) :
    UniqueEntry N s x := by
  intro i hi j hj same
  obtain ⟨p, pk⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
  exact congrArg (entry N) (fresh.personal x x i j p (issued_subset _ _ sub hi)
    (issued_subset _ _ sub hj) pk (same.symm.trans pk)).2

theorem Retained.off_ancestor (held : Retained N s x k (entry N idx))
    (safe : BeePred N.dag k qs) (record : ArchiveRecord N all qs x s)
    (ready : PathReady N qs k c u) (closed : N.dag.Closed all)
    (honest : N.Honest K ops all) (hi : c ∈ all) (up : ops c = .update u τ)
    (hc : Query.challenge a ctr c ∈ qs) (current : Ancestor.Current N ops all c x)
    (distinct : UniqueEntry N (N.dag.atEvent c) x) :
    ¬ Ancestor N ops all (.person x idx) (.layer c 0) := by
  intro path
  obtain ⟨_, ⟨mem, key⟩, _⟩ := path.causal closed honest hi up
  obtain ⟨j, src, absent⟩ := alternative safe record ready closed honest hi up hc current path key
  exact absent (distinct idx mem j src.issued (key.trans src.key.symm) ▸ held)

end Live.Archive

end Proofs.BeeKEM.Security
