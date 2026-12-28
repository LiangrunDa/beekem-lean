module

public import Proofs.BeeKEM.Security.GeneralPrefixes

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {b s all : View} {i : Nat} {xs ys : List Nat}

private theorem replay_step_sweep (honest : N.Honest K ops all) (fresh : SeparatedKeys N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s)
    (rule : FollowsRemovals N (N.dag.batch s))
    (source : ∀ i ∈ N.dag.batch s, Checked N all (N.materialize (N.dag.past i)))
    (eq : (N.dag.batch s).sort = xs ++ i :: ys) :
    let t := Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)
    let M := addedUsers (N.payload s)
    Checked N all (sweep M t) → Checked N all (sweep M (Batch.applyOne t (N.msg i))) := by
  intro t M h
  obtain ⟨hi, _, before⟩ := sorted_prefix eq
  have mem := N.dag.batch_sub s hi
  have hall := sub mem
  have past := (closed i mem).trans sub
  have fit := (materialize_fits N (N.dag.prior s)).pass (xs.map N.msg)
  cases he : N.msg i with
  | add x p =>
    rw [Batch.applyOne]
    split
    · rename_i missing
      rw [sweep.add]
      exact h.add (by simpa only [sweep.space] using fit.space)
        (by simpa only [sweep.key] using missing)
        (registered_fresh hall (x := x) (by rw [he, Message.fresh]))
    · exact h
  | remove x ds =>
    rw [Batch.applyOne, sweep.remove]
    exact h.remove _
  | update x m ds =>
    rw [Batch.applyOne]
    by_cases mark : x ∈ M
    · exact h.splice_marked mark (registered_fresh hall (x := x) (by rw [he, Message.fresh])) _
    have base := materialize_indexed honest
      ((N.dag.prior_lt (show s.Nonempty from ⟨i, mem⟩)).1.trans sub)
    have idx : Indexed N all t := by
      apply base.pass
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      exact ⟨j, sub (N.dag.batch_sub s ((before j).mp hj).1), rfl⟩
    have src := materialize_indexed honest (s := N.dag.atEvent i) (Finset.insert_subset hall past)
    have sender := checked_next_of_separated honest fresh hall (source i hi)
    rw [Network.at_event, he, Message.apply] at src sender
    have dst := idx.one hall
    rw [he, Batch.applyOne] at dst
    have tail := fresh.subgroup hall
    rw [he] at tail
    obtain ⟨member, len⟩ := update_shape honest hall he
    have grow := rule.expansion honest sub closed eq (by rw [Network.isUpdate, he])
    exact h.splice_expansion_of_separated fresh src sender.origins dst grow mark
      (materialize_fits _ _).perfect (materialize_space _ _) fit.perfect idx.unique member len tail

theorem checked_fork_growth_of_separated (honest : N.Honest K ops all) (fresh : SeparatedKeys N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (fork : N.dag.Fork s)
    (prev : Checked N all (N.materialize (N.dag.prior s)))
    (source : ∀ i ∈ N.dag.batch s, Checked N all (N.materialize (N.dag.past i)))
    (rule : FollowsRemovals N (N.dag.batch s)) :
    Checked N all (N.materialize s) := by
  let t := N.materialize (N.dag.prior s)
  let M := addedUsers (N.payload s)
  have pass (xs ys : List Nat) (eq : (N.dag.batch s).sort = xs ++ ys)
      (chk : Checked N all (sweep M (Batch.pass t (xs.map N.msg)))) :
      Checked N all (sweep M (Batch.pass t (N.payload s))) := by
    induction ys generalizing xs with
    | nil => simpa only [Network.payload, eq, List.append_nil] using chk
    | cons i ys ih =>
      apply ih (xs ++ [i]) (by simpa only [List.append_assoc, List.singleton_append] using eq)
      simpa only [List.map_append, List.map_singleton, Batch.pass, List.foldl_append,
        List.foldl_cons, List.foldl_nil] using replay_step_sweep honest fresh sub closed rule
          source eq chk
  have idx : Indexed N all (Batch.pass t (N.payload s)) := by
    apply (materialize_indexed honest ((N.dag.prior_lt fork.1).1.trans sub)).pass
    intro a ha
    obtain ⟨j, hj, rfl⟩ := N.mem_payload.mp ha
    exact ⟨j, sub (N.dag.batch_sub s hj), rfl⟩
  rw [Network.at_fork fork, sweep.merge idx.unique]
  exact ((pass [] _ rfl (sweep.checked prev _)).reblank _).finish

theorem checked_fork_growth (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (fork : N.dag.Fork s)
    (prev : Checked N all (N.materialize (N.dag.prior s)))
    (source : ∀ i ∈ N.dag.batch s, Checked N all (N.materialize (N.dag.past i)))
    (rule : FollowsRemovals N (N.dag.batch s)) :
    Checked N all (N.materialize s) :=
  checked_fork_growth_of_separated honest fresh.separated sub closed fork prev source rule

theorem checked_from_barrier_of_separated (honest : N.Honest K ops all) (fresh : SeparatedKeys N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (bar : Barrier N.dag b s)
    (base : Checked N all (N.materialize b)) (rule : FollowsRemovals N (s \ b)) :
    Checked N all (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : s = b
    · exact eq.symm ▸ base
    have hs : s.Nonempty := (Finset.sdiff_nonempty.mpr
      (show ¬ s ⊆ b from fun le ↦ eq (Finset.Subset.antisymm le bar.sub))).mono Finset.sdiff_subset
    have prev (i : Nat) (hi : i ∈ N.dag.batch s) :
        Checked N all (N.materialize (N.dag.past i)) := by
      have lt := N.dag.past_lt closed (N.dag.batch_sub s hi)
      exact ih _ lt (lt.1.trans sub) (N.dag.past_closed _)
        (bar.past closed (bar.batch_sub eq hi))
        (rule.subset (Finset.sdiff_subset_sdiff_left _ lt.1))
    by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
    · obtain ⟨i, hi, he⟩ := event
      have mem : i ∈ N.dag.batch s := by rw [he, N.dag.batch_event]; simp
      rw [he]
      exact checked_next_of_separated honest fresh (sub hi) (prev _ mem)
    have fork : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
    have lt := N.dag.prior_lt hs
    exact checked_fork_growth_of_separated honest fresh sub closed fork
      (ih _ lt (lt.1.trans sub) (N.dag.prior_closed closed) (bar.restrict (bar.le_prior eq) lt.1)
        (rule.subset (Finset.sdiff_subset_sdiff_left _ lt.1)))
      prev (rule.subset (bar.batch_sub eq))

theorem checked_from_barrier (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (bar : Barrier N.dag b s)
    (base : Checked N all (N.materialize b)) (rule : FollowsRemovals N (s \ b)) :
    Checked N all (N.materialize s) :=
  checked_from_barrier_of_separated honest fresh.separated sub closed bar base rule

theorem checked_growth_of_separated (honest : N.Honest K ops all) (fresh : SeparatedKeys N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (fork : N.dag.Fork s)
    (prev : Checked N all (N.materialize (N.dag.prior s)))
    (rule : FollowsRemovals N (N.dag.batch s)) :
    Checked N all (N.materialize s) := by
  apply checked_from_barrier_of_separated honest fresh sub closed (Barrier.split_of_nonempty _ fork.1) prev
  rwa [prior_diff_batch]

theorem checked_growth (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (fork : N.dag.Fork s)
    (prev : Checked N all (N.materialize (N.dag.prior s)))
    (rule : FollowsRemovals N (N.dag.batch s)) :
    Checked N all (N.materialize s) :=
  checked_growth_of_separated honest fresh.separated sub closed fork prev rule

theorem checked_additions (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (no : NoRemovals N s) :
    Checked N all (N.materialize s) := by
  have bar : Barrier N.dag ∅ s := ⟨Finset.empty_subset _, fun _ _ _ ↦ Finset.empty_subset _⟩
  exact checked_from_barrier honest fresh sub closed bar (checked_start _ _)
    (by simpa using no.follows)

def OrderedBatches (N : Network U P) (s : View) : Prop :=
  ∀ j : Nat, let v := N.dag.prior^[j] s
             N.dag.Fork v → FollowsRemovals N (N.dag.batch v)

omit [DecidableEq U] in
theorem OrderedBatches.prior (h : OrderedBatches N s) : OrderedBatches N (N.dag.prior s) :=
  fun j ↦ h (j + 1)

omit [DecidableEq U] in
theorem GeneralRounds.ordered (h : GeneralRounds N s) : OrderedBatches N s := by
  induction h with
  | empty =>
    intro j
    have eq : N.dag.prior^[j] ∅ = ∅ := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih]; simp [DAG.prior]
    rw [eq]
    intro _ fork
    exact (Finset.not_nonempty_empty fork.1).elim
  | event i _ ih =>
    intro j
    cases j with
    | zero =>
      intro _ fork
      exact (fork.2 i (Finset.mem_insert_self ..) rfl).elim
    | succ j => rw [Function.iterate_succ_apply, N.dag.prior_event]; exact ih j
  | mixed _ tracks _ ih =>
    intro j
    cases j with
    | zero => exact fun _ ↦ tracks.follows
    | succ j => exact ih j

theorem OrderedBatches.checked_of_separated (h : OrderedBatches N s) (sub : s ⊆ all)
    (closed : N.dag.Closed s) (honest : N.Honest K ops all) (fresh : SeparatedKeys N ops all) :
    Checked N all (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := N.dag.prior_lt hs
      have prev := ih _ lt h.prior (lt.1.trans sub) (N.dag.prior_closed closed)
      by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
      · obtain ⟨i, hi, eq⟩ := event
        rw [eq, N.dag.prior_event] at prev
        rw [eq]
        exact checked_next_of_separated honest fresh (sub hi) prev
      have fork : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
      exact checked_growth_of_separated honest fresh sub closed fork prev (h 0 fork)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact checked_start _ _

theorem OrderedBatches.checked (h : OrderedBatches N s) (sub : s ⊆ all)
    (closed : N.dag.Closed s) (honest : N.Honest K ops all) (fresh : Fresh N ops all) :
    Checked N all (N.materialize s) :=
  OrderedBatches.checked_of_separated h sub closed honest fresh.separated

variable {c κ ctr : Nat} {qs : List (Query U)} {a u : U} {τ : Tape P}

theorem BeePred.symbolic_batches (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (order : OrderedBatches N (N.dag.past c)) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) :=
  safe.symbolic snap closed honest fresh hc hi up (checked_next honest fresh hi
    (order.checked (closed _ hi) (N.dag.past_closed _) honest fresh))

theorem BeePred.symbolic_additions (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (no : NoRemovals N (N.dag.past c)) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) :=
  safe.symbolic snap closed honest fresh hc hi up (checked_next honest fresh hi
    (checked_additions honest fresh (closed _ hi) (N.dag.past_closed _) no))

end Proofs.BeeKEM.Security
