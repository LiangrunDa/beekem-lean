module

public import Proofs.BeeKEM.Security.GeneralHalves

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {b s all : View} {x : U} {i j : Nat} {xs ys : List Nat}

def LocalRemoval (N : Network U P) (x : U) (s : View) : Prop :=
  ∀ i ∈ s, ∀ u m ds, N.msg i = .update u m ds → ∀ j ∈ s, j < i → (N.msg j).Removes x →
    j ∈ N.dag.past i ∨ u = x ∨ OutsideHalf u x (N.materialize (N.dag.past i))

theorem LocalRemoval.subset (h : LocalRemoval N x all) (sub : s ⊆ all) : LocalRemoval N x s :=
  fun i hi u m ds he j hj ↦ h i (sub hi) u m ds he j (sub hj)

theorem SeesRemoval.local_rule (h : SeesRemoval N x s) : LocalRemoval N x s :=
  fun i hi _ _ _ he j hj lt rem ↦ .inl (h i hi (by rw [Network.isUpdate, he]) j hj lt rem)

theorem absent_after_removal (honest : N.Honest K ops all) (sub : s ⊆ all)
    (hj : j ∈ s) (rem : (N.msg j).Removes x)
    (no : ∀ k ∈ s, j < k → ¬ (N.msg k).Adds x) : (N.materialize s).key x = none := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs : s.Nonempty := ⟨j, hj⟩
    have lt := N.dag.prior_lt hs
    have prior (h : j ∈ N.dag.prior s) : (N.materialize (N.dag.prior s)).key x = none :=
      ih _ lt (lt.1.trans sub) h (fun k hk ↦ no k (lt.1 hk))
    by_contra live
    have member : (N.materialize s).Member x := Option.ne_none_iff_exists'.mp live
    by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
    · obtain ⟨i, hi, he⟩ := event
      obtain ⟨enabled, send⟩ := honest _ (sub hi)
      rw [he, Network.at_event, send, Action.apply_send,
        ← Action.applyOne_send (materialize_fits _ _).perfect enabled, ← send,
        Batch.one_member] at member
      have old : j ∈ N.dag.past i := by
        rw [he] at hj
        exact (Finset.mem_insert.mp hj).resolve_left (fun eq ↦ member.2 (eq ▸ rem))
      have gone := prior (by rwa [he, N.dag.prior_event])
      rw [he, N.dag.prior_event] at gone
      obtain ⟨p, hp⟩ := member.1.resolve_right (no _ hi (N.dag.ranked old))
      simp [gone] at hp
    · have fork : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
      rw [Network.fork_membership fork] at member
      have old : j ∈ N.dag.prior s := by
        rw [← N.dag.partition s] at hj
        exact (Finset.mem_union.mp hj).resolve_right (fun h ↦ member.2 ⟨j, h, rem⟩)
      rcases member.1 with ⟨p, hp⟩ | ⟨k, hk, add⟩
      · simp [prior old] at hp
      · exact no k (N.dag.batch_sub _ hk) (N.dag.ranked (N.dag.before_batch old hk)) add

namespace AccountBelow

private theorem step (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s)
    (sep : SeparateChanges N (N.dag.batch s)) (rule : LocalRemoval N x (N.dag.batch s))
    (source : ∀ i ∈ N.dag.batch s, Account N all x (N.materialize (N.dag.past i)))
    (eq : (N.dag.batch s).sort = xs ++ i :: ys) :
    let t := Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)
    let M := addedUsers (N.payload s)
    AccountBelow N all x (sweep M t) →
      AccountBelow N all x (sweep M (Batch.applyOne t (N.msg i))) := by
  intro t M h
  obtain ⟨hi, _, before⟩ := sorted_prefix eq
  have mem := N.dag.batch_sub s hi
  have hall := sub mem
  have past := (closed i mem).trans sub
  have fit := (materialize_fits N (N.dag.prior s)).pass (xs.map N.msg)
  cases he : N.msg i with
  | add y p =>
    rw [Batch.applyOne]
    split
    · rw [sweep.add]
      exact h.add (by simpa only [sweep.space] using fit.space) _ _
    · exact h
  | remove y ds =>
    rw [Batch.applyOne, sweep.remove]
    exact h.remove _
  | update u m ds =>
    rw [Batch.applyOne]
    by_cases absent : t.key u = none
    · rw [splice_of_absent absent]
      exact h
    by_cases mark : u ∈ M
    · rw [sweep.splice_marked mark]
      exact h.splice_empty _ _ _
    have base := materialize_indexed honest
      ((N.dag.prior_lt (show s.Nonempty from ⟨i, mem⟩)).1.trans sub)
    have idx : Indexed N all t := by
      apply base.pass
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      exact ⟨j, sub (N.dag.batch_sub s ((before j).mp hj).1), rfl⟩
    have sender := (source i hi).next honest fresh hall past
    rw [Network.at_event, he, Message.apply] at sender
    have dst := idx.one hall
    rw [he, Batch.applyOne] at dst
    obtain ⟨member, len⟩ := update_shape honest hall he
    have up : N.isUpdate i = true := by rw [Network.isUpdate, he]
    obtain ⟨exp, out, _⟩ := sep.prefix honest sub closed eq up
    apply h.splice_expansion sender dst exp _ mark (fun e ↦ absent (out u e))
      (materialize_fits _ _).perfect (materialize_space _ _) fit.perfect idx.unique member len
    intro removed
    obtain ⟨_, hm, rem⟩ := mem_removedUsers.mp removed
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hb, lt⟩ := (before _).mp hj
    rcases rule _ hi _ _ _ he _ hb lt rem with visible | same | split
    · apply OutsideHalf.of_absent
      apply absent_after_removal honest past visible rem
      intro k hk jk add
      have cur : k ∈ N.dag.batch s := Finset.mem_filter.mpr
        ⟨closed _ mem hk, (Finset.mem_filter.mp hb).2.trans jk.le⟩
      exact sep _ hi up k cur (N.dag.ranked hk) j hb lt x add rem
    · exact (absent (out u (same.symm ▸ removed))).elim
    · exact split

end AccountBelow

namespace Account

theorem fork_local (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (hf : N.dag.Fork s)
    (prev : Account N all x (N.materialize (N.dag.prior s)))
    (source : ∀ i ∈ N.dag.batch s, Account N all x (N.materialize (N.dag.past i)))
    (sep : SeparateChanges N (N.dag.batch s)) (rule : LocalRemoval N x (N.dag.batch s)) :
    Account N all x (N.materialize s) := by
  let t := N.materialize (N.dag.prior s)
  let M := addedUsers (N.payload s)
  have pass (xs ys : List Nat) (eq : (N.dag.batch s).sort = xs ++ ys)
      (acc : AccountBelow N all x (sweep M (Batch.pass t (xs.map N.msg)))) :
      AccountBelow N all x (sweep M (Batch.pass t (N.payload s))) := by
    induction ys generalizing xs with
    | nil => simpa only [Network.payload, eq, List.append_nil] using acc
    | cons i ys ih =>
      apply ih (xs ++ [i]) (by simpa only [List.append_assoc, List.singleton_append] using eq)
      simpa only [List.map_append, List.map_singleton, Batch.pass, List.foldl_append,
        List.foldl_cons, List.foldl_nil] using
          AccountBelow.step honest fresh sub closed sep rule source eq acc
  have idx : Indexed N all (Batch.pass t (N.payload s)) := by
    apply (materialize_indexed honest ((N.dag.prior_lt hf.1).1.trans sub)).pass
    intro a ha
    obtain ⟨j, hj, rfl⟩ := N.mem_payload.mp ha
    exact ⟨j, sub (N.dag.batch_sub s hj), rfl⟩
  rw [Network.at_fork hf, sweep.merge idx.unique]
  exact ((pass [] _ rfl (prev.swept _).below).reblank _).finish

theorem local_from_barrier (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (bar : Barrier N.dag b s)
    (base : Account N all x (N.materialize b))
    (sep : SeparateChanges N (s \ b)) (rule : LocalRemoval N x (s \ b)) :
    Account N all x (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : s = b
    · exact eq.symm ▸ base
    have hs : s.Nonempty := (Finset.sdiff_nonempty.mpr
      (show ¬ s ⊆ b from fun le ↦ eq (Finset.Subset.antisymm le bar.sub))).mono Finset.sdiff_subset
    have prev (i : Nat) (hi : i ∈ N.dag.batch s) :
        Account N all x (N.materialize (N.dag.past i)) := by
      have lt := N.dag.past_lt closed (N.dag.batch_sub s hi)
      have inc := Finset.sdiff_subset_sdiff_left b lt.1
      exact ih _ lt (lt.1.trans sub) (N.dag.past_closed _) (bar.past closed (bar.batch_sub eq hi))
        (sep.subset inc) (rule.subset inc)
    by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
    · obtain ⟨i, hi, he⟩ := event
      have mem : i ∈ N.dag.batch s := by rw [he, N.dag.batch_event]; simp
      rw [he]
      exact (prev _ mem).next honest fresh (sub hi) ((closed _ hi).trans sub)
    have hf : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
    have lt := N.dag.prior_lt hs
    have inc := Finset.sdiff_subset_sdiff_left b lt.1
    exact fork_local honest fresh sub closed hf
      (ih _ lt (lt.1.trans sub) (N.dag.prior_closed closed) (bar.restrict (bar.le_prior eq) lt.1)
        (sep.subset inc) (rule.subset inc))
      prev (sep.subset (bar.batch_sub eq)) (rule.subset (bar.batch_sub eq))

end Account

variable {qs : List (Query U)} {c κ ctr : Nat} {a u : U} {τ : Tape P}

def LocalBatches (N : Network U P) (qs : List (Query U)) (s : View) : Prop :=
  ∀ n : Nat, let v := N.dag.prior^[n] s
             N.dag.Fork v → SeparateChanges N (N.dag.batch v) ∧
               ∀ x seen, Query.compromise x seen ∈ qs → LocalRemoval N x (N.dag.batch v)

theorem AccountBatches.local_batches (h : AccountBatches N qs s) : LocalBatches N qs s :=
  fun n hf ↦ ⟨(h n hf).1, fun x v hx ↦ ((h n hf).2 x v hx).local_rule⟩

theorem LocalBatches.prior (h : LocalBatches N qs s) : LocalBatches N qs (N.dag.prior s) :=
  fun n ↦ h (n + 1)

theorem LocalBatches.owner (h : LocalBatches N qs s) (sub : s ⊆ all) (closed : N.dag.Closed s)
    (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    {seen : View} (hx : Query.compromise x seen ∈ qs) :
    Account N all x (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := N.dag.prior_lt hs
      have prev := ih _ lt h.prior (lt.1.trans sub) (N.dag.prior_closed closed)
      by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
      · obtain ⟨i, hi, eq⟩ := event
        rw [eq, N.dag.prior_event] at prev
        rw [eq]
        exact prev.next honest fresh (sub hi) ((closed _ hi).trans sub)
      have hf : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
      obtain ⟨sep, rule⟩ := h 0 hf
      apply Account.local_from_barrier honest fresh sub closed
        (Barrier.split_of_nonempty _ hs) prev
      · rwa [prior_diff_batch]
      · rw [prior_diff_batch]
        exact rule _ _ hx
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Network.start]
      exact Account.blank (by trivial) (by trivial)

theorem LocalBatches.state (h : LocalBatches N qs s) (sub : s ⊆ all) (closed : N.dag.Closed s)
    (honest : N.Honest K ops all) (fresh : Fresh N ops all) :
    AccountState N qs all s := by
  have anon : AccountBatches N [] s := fun n hf ↦ ⟨(h n hf).1, by simp⟩
  have base := anon.state sub closed honest fresh
  exact ⟨base.roots, base.senders, fun _ _ hx ↦ h.owner sub closed honest fresh hx⟩

theorem BeePred.symbolic_local_batches (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (schedule : LocalBatches N qs (N.dag.past c)) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) := by
  have prev := schedule.state (closed _ hi) (N.dag.past_closed _) honest fresh
  have current := prev.next honest fresh hi (closed _ hi)
  exact safe.symbolic_by_account snap closed honest fresh hc hi up current.senders current.owners

end Proofs.BeeKEM.Security
