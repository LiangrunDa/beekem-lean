module

public import Proofs.BeeKEM.Security.GeneralOrder

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {b s all : View} {i : Nat}

theorem Tracks.of_updates_first
    (front : ∀ i ∈ s, N.isUpdate i = true → ∀ j ∈ s, j < i → N.isUpdate j = true) :
    Tracks N s := by
  intro i hi up
  constructor
  · intro j hj lt no
    exact (Bool.false_ne_true (no.symm.trans (front i hi up j hj lt))).elim
  · intro j hj _ _ _ x rem
    obtain ⟨mem, earlier⟩ := Finset.mem_inter.mp hj
    have hu := front i hi up j mem (N.dag.ranked earlier)
    cases he : N.msg j <;> simp [Network.isUpdate, he, Message.Removes] at hu rem

theorem Tracks.of_updates (up : ∀ i ∈ s, N.isUpdate i = true) : Tracks N s :=
  of_updates_first fun _ _ _ j hj _ ↦ up j hj

theorem Tracks.of_membership
    (structural : ∀ i ∈ s, ∀ u m ds, N.msg i ≠ .update u m ds) : Tracks N s := by
  intro i hi up
  cases he : N.msg i with
  | update => exact (structural i hi _ _ _ he).elim
  | _ => simp [Network.isUpdate, he] at up

variable [DecidableEq U] {t : Tree U P} {xs ys : List Nat}

theorem ReplayAligned.structural (no : ∀ i ∈ ys, N.isUpdate i ≠ true) : ReplayAligned N t ys := by
  induction ys generalizing t with
  | nil => trivial
  | cons i ys ih =>
    refine ⟨?_, ih fun j hj ↦ no j (List.mem_cons_of_mem _ hj)⟩
    intro u m ds eq _
    exact (no i (List.mem_cons_self ..) (by rw [Network.isUpdate, eq])).elim

private theorem Tracks.replay_aux (tracks : Tracks N (s \ b)) (honest : N.Honest K ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (bar : Barrier N.dag b s)
    (eq : (s \ b).sort = xs ++ ys)
    (frame : skeleton N.initial t =
      skeleton N.initial (Batch.pass (N.materialize b) (xs.map N.msg))) :
    ReplayAligned N t ys := by
  induction ys generalizing t xs with
  | nil => trivial
  | cons i ys ih =>
    constructor
    · intro u m ds he _
      have up : N.isUpdate i = true := by rw [Network.isUpdate, he]
      have hi : i ∈ s \ b := (Finset.mem_sort (· ≤ ·)).mp (by simp [eq])
      have past := closed _ (Finset.mem_sdiff.mp hi).1
      have stable : NoReadd N (N.dag.past i \ b) := by
        apply (tracks i hi up).2.subset
        intro j hj
        obtain ⟨before, out⟩ := Finset.mem_sdiff.mp hj
        exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨past before, out⟩, before⟩
      have same : skeleton N.initial (N.materialize (N.dag.past i)) = skeleton N.initial t := by
        rw [skeleton.materialize honest (past.trans sub) (bar.past closed hi) stable, frame,
          skeleton.pass_filter N, skeleton.pass_filter N N.initial (N.materialize b) xs,
          tracks.prefix closed eq up]
      exact Seating.Keeps.of_eq (by simpa only [skeleton.seats_eq] using congrArg seats same)
    · apply ih (xs := xs ++ [i])
      · simpa only [List.append_assoc, List.singleton_append] using eq
      · simpa [Batch.pass] using skeleton.one frame (N.msg i)

theorem Tracks.replay (tracks : Tracks N (s \ b)) (honest : N.Honest K ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (bar : Barrier N.dag b s) (ne : s ≠ b)
    (hs : s.Nonempty) :
    ReplayAligned N (N.materialize (N.dag.prior s)) (N.dag.batch s).sort := by
  by_cases up : ∃ i ∈ N.dag.batch s, N.isUpdate i = true
  · obtain ⟨i, hi, hu⟩ := up
    have lt := N.dag.prior_lt hs
    have stable : NoReadd N (N.dag.prior s \ b) := by
      apply (tracks i (bar.batch_sub ne hi) hu).2.subset
      intro j hj
      exact Finset.mem_inter.mpr ⟨Finset.sdiff_subset_sdiff_left _ lt.1 hj,
        N.dag.before_batch (Finset.mem_sdiff.mp hj).1 hi⟩
    exact tracks.replay_aux honest sub closed bar (bar.split_sort ne)
      (skeleton.materialize honest (lt.1.trans sub) (bar.restrict (bar.le_prior ne) lt.1)
        stable N.initial)
  · exact ReplayAligned.structural fun i hi hu ↦ up ⟨i, (Finset.mem_sort _).mp hi, hu⟩

theorem checked_tracked (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (bar : Barrier N.dag b s)
    (base : Checked N all (N.materialize b)) (tracks : Tracks N (s \ b)) :
    Checked N all (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : s = b
    · exact eq.symm ▸ base
    have hs : s.Nonempty := (Finset.sdiff_nonempty.mpr
      (show ¬ s ⊆ b from fun le ↦ eq (Finset.Subset.antisymm le bar.sub))).mono Finset.sdiff_subset
    have prev (i : Nat) (hi : i ∈ s \ b) : Checked N all (N.materialize (N.dag.past i)) := by
      have lt := N.dag.past_lt closed (Finset.mem_sdiff.mp hi).1
      exact ih _ lt (lt.1.trans sub) (N.dag.past_closed _) (bar.past closed hi)
        (tracks.subset (Finset.sdiff_subset_sdiff_left _ lt.1))
    by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
    · obtain ⟨i, hi, he⟩ := event
      have mem : i ∈ N.dag.batch s := by rw [he, N.dag.batch_event]; simp
      rw [he]
      exact checked_next honest fresh (sub hi) (prev _ (bar.batch_sub eq mem))
    have fork : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
    have lt := N.dag.prior_lt hs
    exact checked_fork_aligned honest fresh sub closed fork
      (ih _ lt (lt.1.trans sub) (N.dag.prior_closed closed) (bar.restrict (bar.le_prior eq) lt.1)
        (tracks.subset (Finset.sdiff_subset_sdiff_left _ lt.1)))
      (fun i hi _ _ _ _ ↦ prev i (bar.batch_sub eq hi))
      (tracks.replay honest sub closed bar eq hs)

theorem checked_mixed (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (fork : N.dag.Fork s)
    (prev : Checked N all (N.materialize (N.dag.prior s))) (tracks : Tracks N (N.dag.batch s)) :
    Checked N all (N.materialize s) := by
  apply checked_tracked honest fresh sub closed (Barrier.split_of_nonempty _ fork.1) prev
  rwa [prior_diff_batch]

theorem checked_updates (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (fork : N.dag.Fork s)
    (prev : Checked N all (N.materialize (N.dag.prior s)))
    (up : ∀ i ∈ N.dag.batch s, N.isUpdate i = true) :
    Checked N all (N.materialize s) :=
  checked_mixed honest fresh sub closed fork prev (.of_updates up)

inductive GeneralRounds (N : Network U P) : View → Prop where
  | empty : GeneralRounds N ∅
  | event (i : Nat) : GeneralRounds N (N.dag.past i) → GeneralRounds N (N.dag.atEvent i)
  | mixed {s : View} : N.dag.Fork s → Tracks N (N.dag.batch s) →
      GeneralRounds N (N.dag.prior s) → GeneralRounds N s

omit [DecidableEq U] in
theorem Rounds.general (h : Rounds N s) : GeneralRounds N s := by
  induction h with
  | empty => exact .empty
  | event i _ ih => exact .event i ih
  | membership hf structural _ ih => exact .mixed hf (.of_membership structural) ih
  | updates hf joint _ ih =>
    refine .mixed hf (.of_updates ?_) ih
    intro j hj
    obtain ⟨_, _, _, _, he⟩ := joint j hj
    rw [Network.isUpdate, he]

theorem GeneralRounds.checked (h : GeneralRounds N s) (sub : s ⊆ all) (closed : N.dag.Closed s)
    (honest : N.Honest K ops all) (fresh : Fresh N ops all) :
    Checked N all (N.materialize s) := by
  induction h with
  | empty => exact checked_start _ _
  | event i _ ih =>
    exact checked_next honest fresh (sub (Finset.mem_insert_self i _))
      (ih ((Finset.subset_insert _ _).trans sub) (N.dag.past_closed _))
  | mixed hf tracks _ ih =>
    exact checked_mixed honest fresh sub closed hf
      (ih ((N.dag.prior_lt hf.1).1.trans sub) (N.dag.prior_closed closed)) tracks

variable {c κ ctr : Nat} {qs : List (Query U)} {a u : U} {τ : Tape P}

theorem BeePred.symbolic_mixed (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (rounds : GeneralRounds N (N.dag.past c)) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) :=
  safe.symbolic snap closed honest fresh hc hi up (checked_next honest fresh hi
    (rounds.checked (closed _ hi) (N.dag.past_closed _) honest fresh))

theorem BeePred.symbolic_tracked (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (tracks : Tracks N (N.dag.past c)) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) := by
  apply safe.symbolic snap closed honest fresh hc hi up
  apply checked_next honest fresh hi
  have base : Barrier N.dag ∅ (N.dag.past c) := ⟨Finset.empty_subset _, fun _ _ _ ↦
    Finset.empty_subset _⟩
  exact checked_tracked honest fresh (closed _ hi) (N.dag.past_closed _) base
    (checked_start _ _) (by simpa using tracks)

end Proofs.BeeKEM.Security
