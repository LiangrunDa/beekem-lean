module

public import Proofs.BeeKEM.Security.Catalogue

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {P : Suite} {U : Type} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {s all : View} {i c κ ctr : Nat} {qs : List (Query U)}
  {a u : U} {τ : Tape P}

structure Checked (N : Network U P) (all : View) (t : Tree U P) : Prop where
  unique : t.Unique
  origins : Certified (Registered N all) (broadcasts N all) t
  roots : NoRootBelow (IsGroup N all) t

theorem checked_start (N : Network U P) (all : View) :
    Checked N all (N.materialize ∅) := by
  rw [Network.start]
  exact ⟨by simp [Tree.createGroup, Tree.Unique, Tree.Apart, Tree.key],
    Certified.create (registered_creator _ _) _, NoRootBelow.create _ _⟩

theorem checked_next_of_separated (honest : N.Honest K ops all) (fresh : SeparatedKeys N ops all) (hi : i ∈ all)
    (prev : Checked N all (N.materialize (N.dag.past i))) :
    Checked N all (N.materialize (N.dag.atEvent i)) := by
  obtain ⟨enabled, send⟩ := honest i hi
  rw [Network.at_event, send, Action.apply_send]
  constructor
  · have un := prev.unique
    cases he : ops i with
    | add x y k =>
      rw [he] at enabled
      exact Tree.unique_add un enabled.2 _
    | remove => exact Tree.unique_remove un _
    | update => exact Tree.unique_install un _ _
  · apply prev.origins.next enabled _ _ (fresh.spare hi) (materialize_fits _ _).perfect
    · intro x p he
      exact registered_fresh hi (send ▸ he)
    · intro v hv
      exact mem_broadcasts.mpr ⟨i, hi, send ▸ hv⟩
  · apply prev.roots.next (materialize_space N _)
    rw [← send]
    exact fresh.subgroup hi

theorem checked_next (honest : N.Honest K ops all) (fresh : Fresh N ops all) (hi : i ∈ all)
    (prev : Checked N all (N.materialize (N.dag.past i))) :
    Checked N all (N.materialize (N.dag.atEvent i)) :=
  checked_next_of_separated honest fresh.separated hi prev

def Sequential (g : DAG) (s : View) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → i ∈ g.past j

theorem checked_sequential (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (seq : Sequential N.dag s) :
    Checked N all (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let j := s.max' hs
      have hj : j ∈ s := s.max'_mem hs
      have eq : s = N.dag.atEvent j := by
        refine Finset.Subset.antisymm ?_ (N.dag.event_subset closed hj)
        intro l hl
        rcases (show l ≤ j from Finset.le_max' _ _ hl).eq_or_lt with rfl | lt
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (seq _ hl _ hj lt)
      have past := closed _ hj
      have prev := ih _ (N.dag.past_lt closed hj) (past.trans sub) (N.dag.past_closed _)
        (fun l hl k hk ↦ seq l (past hl) k (past hk))
      rw [eq]
      exact checked_next honest fresh (sub hj) prev
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact checked_start N all

def Disclosed (N : Network U P) (qs : List (Query U)) (κ : Nat) (all : View) (c : Nat)
    (p : P.PK) : Prop := Exposed N qs κ p ∨ OtherGroup N all c p

theorem BeePred.symbolic (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (checked : Checked N all (N.materialize (N.dag.atEvent c))) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) := by
  obtain ⟨layer, hr⟩ := head_layer hi honest up
  have sub := N.dag.event_subset closed hi
  exact checked.origins.blocks (leaked := Exposed N qs κ) (revealed := OtherGroup N all c)
    fresh.different checked.unique hr checked.roots
    (fun _ he ↦ ⟨he.hasPersonal snap, safe.archive_separation snap fresh.personal hc sub
      (fun j hj ↦ honest j (sub hj)) he⟩)
    (fun _ he ↦ fresh.others hi layer he)

theorem BeePred.symbolic_sequential (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (seq : Sequential N.dag (N.dag.past c)) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) :=
  safe.symbolic snap closed honest fresh hc hi up (checked_next honest fresh hi
    (checked_sequential honest fresh (closed c hi) (N.dag.past_closed c) seq))

end Proofs.BeeKEM.Security
