module

public import Proofs.BeeKEM.Security.GeneralAccounts

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {b s all : View} {qs : List (Query U)}
  {i c κ ctr : Nat} {a u : U} {τ : Tape P}

def AccountBatches (N : Network U P) (qs : List (Query U)) (s : View) : Prop :=
  ∀ n : Nat, let v := N.dag.prior^[n] s
             N.dag.Fork v → SeparateChanges N (N.dag.batch v) ∧
               ∀ x seen, Query.compromise x seen ∈ qs → SeesRemoval N x (N.dag.batch v)

theorem AccountBatches.prior (h : AccountBatches N qs s) :
    AccountBatches N qs (N.dag.prior s) := fun n ↦ h (n + 1)

theorem Rounds.account_batches (h : Rounds N s) (qs : List (Query U)) :
    AccountBatches N qs s := by
  induction h with
  | empty =>
    intro j
    have eq : N.dag.prior^[j] ∅ = ∅ := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih]; simp [DAG.prior]
    rw [eq]
    intro _ hf
    exact (Finset.not_nonempty_empty hf.1).elim
  | event i _ ih =>
    intro j
    cases j with
    | zero =>
      intro _ hf
      exact (hf.2 i (Finset.mem_insert_self ..) rfl).elim
    | succ j => rw [Function.iterate_succ_apply, N.dag.prior_event]; exact ih j
  | updates hf joint _ ih =>
    intro j
    cases j with
    | zero =>
      intro _ _
      refine ⟨SeparateChanges.of_no_adds ?_, fun x _ _ ↦ SeesRemoval.of_never_removed ?_⟩
      · intro i hi
        obtain ⟨_, _, _, _, he⟩ := joint i hi
        simp [he, Message.added]
      · intro i hi
        obtain ⟨_, _, _, _, he⟩ := joint i hi
        simp [he, Message.Removes]
    | succ j => exact ih j
  | membership hf structural _ ih =>
    intro j
    cases j with
    | zero =>
      intro v _
      have no (i) (hi : i ∈ N.dag.batch v) (up : N.isUpdate i = true) : False := by
        cases he : N.msg i with
        | update => exact structural i hi _ _ _ he
        | _ => simp [Network.isUpdate, he] at up
      exact ⟨fun i hi up ↦ (no i hi up).elim, fun _ _ _ i hi up ↦ (no i hi up).elim⟩
    | succ j => exact ih j

variable [DecidableEq U]

theorem roots_event (honest : N.Honest K ops all) (fresh : Fresh N ops all) (hi : i ∈ all)
    (prev : NoRootBelow (IsGroup N all) (N.materialize (N.dag.past i))) :
    NoRootBelow (IsGroup N all) (N.materialize (N.dag.atEvent i)) := by
  obtain ⟨_, send⟩ := honest _ hi
  rw [Network.at_event, send, Action.apply_send]
  exact prev.next (materialize_space _ _) (by rw [← send]; exact fresh.subgroup hi)

theorem roots_from_barrier (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (bar : Barrier N.dag b s)
    (base : NoRootBelow (IsGroup N all) (N.materialize b)) (keep : RetainsNew N (s \ b)) :
    NoRootBelow (IsGroup N all) (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : s = b
    · exact eq.symm ▸ base
    have hs : s.Nonempty := (Finset.sdiff_nonempty.mpr
      (show ¬ s ⊆ b from fun le ↦ eq (Finset.Subset.antisymm le bar.sub))).mono Finset.sdiff_subset
    have lt := N.dag.prior_lt hs
    have prev := ih _ lt (lt.1.trans sub) (N.dag.prior_closed closed)
      (bar.restrict (bar.le_prior eq) lt.1) (keep.subset (Finset.sdiff_subset_sdiff_left _ lt.1))
    by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
    · obtain ⟨i, hi, he⟩ := event
      rw [he, N.dag.prior_event] at prev
      rw [he]
      exact roots_event honest fresh (sub hi) prev
    have hf : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
    exact roots_fork honest fresh sub hf prev ((keep.subset (bar.batch_sub eq)).guarded closed)

structure AccountState (N : Network U P) (qs : List (Query U)) (all s : View) : Prop where
  roots : NoRootBelow (IsGroup N all) (N.materialize s)
  senders : SenderPositions N all s
  owners : ∀ x seen, Query.compromise x seen ∈ qs → Account N all x (N.materialize s)

namespace AccountState

theorem start (N : Network U P) (qs : List (Query U)) (all : View) :
    AccountState N qs all ∅ := by
  refine ⟨(checked_start _ _).roots, fun _ hi ↦ (Finset.notMem_empty _ hi).elim, ?_⟩
  intro x seen hx
  rw [Network.start]
  exact Account.blank (by trivial) (by trivial)

theorem next (h : AccountState N qs all (N.dag.past i))
    (honest : N.Honest K ops all) (fresh : Fresh N ops all) (hi : i ∈ all)
    (past : N.dag.past i ⊆ all) : AccountState N qs all (N.dag.atEvent i) := by
  have root := roots_event honest fresh hi h.roots
  refine ⟨root, ?_, fun x seen hx ↦ (h.owners x seen hx).next honest fresh hi past⟩
  intro j hj up
  rcases Finset.mem_insert.mp hj with rfl | hmem
  · exact root
  · exact h.senders j hmem up

theorem fork (prev : AccountState N qs all (N.dag.prior s))
    (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (hf : N.dag.Fork s)
    (sep : SeparateChanges N (N.dag.batch s))
    (seen : ∀ x v, Query.compromise x v ∈ qs → SeesRemoval N x (N.dag.batch s)) :
    AccountState N qs all s := by
  have bar := Barrier.split_of_nonempty N.dag hf.1
  refine ⟨roots_fork honest fresh sub hf prev.roots (sep.retains.guarded closed), ?_, ?_⟩
  · intro i hi up
    by_cases old : i ∈ N.dag.prior s
    · exact prev.senders i old up
    have past := bar.past closed (Finset.mem_sdiff.mpr ⟨hi, old⟩)
    apply roots_event honest fresh (sub hi)
    apply roots_from_barrier honest fresh ((closed i hi).trans sub)
      (N.dag.past_closed _) past prev.roots
    apply sep.retains.subset
    rw [← prior_diff_batch]
    exact Finset.sdiff_subset_sdiff_left _ (closed _ hi)
  · intro x v hx
    apply Account.from_barrier honest fresh sub closed bar (prev.owners x v hx)
    · rwa [prior_diff_batch]
    · rw [prior_diff_batch]
      exact seen _ _ hx

end AccountState

theorem AccountBatches.state (schedule : AccountBatches N qs s) (sub : s ⊆ all)
    (closed : N.dag.Closed s) (honest : N.Honest K ops all) (fresh : Fresh N ops all) :
    AccountState N qs all s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := N.dag.prior_lt hs
      have prev := ih _ lt schedule.prior (lt.1.trans sub) (N.dag.prior_closed closed)
      by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
      · obtain ⟨i, hi, eq⟩ := event
        rw [eq, N.dag.prior_event] at prev
        rw [eq]
        exact prev.next honest fresh (sub hi) ((closed _ hi).trans sub)
      have hf : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
      exact prev.fork honest fresh sub closed hf (schedule 0 hf).1 (schedule 0 hf).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact AccountState.start _ _ _

theorem BeePred.symbolic_account_batches (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (schedule : AccountBatches N qs (N.dag.past c)) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) := by
  have prev := schedule.state (closed _ hi) (N.dag.past_closed _) honest fresh
  have current := prev.next honest fresh hi (closed _ hi)
  exact safe.symbolic_by_account snap closed honest fresh hc hi up current.senders current.owners

end Proofs.BeeKEM.Security
