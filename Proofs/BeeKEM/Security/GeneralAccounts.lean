module

public import Proofs.BeeKEM.Security.GeneralProtection

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {b s all : View} {x : U} {i : Nat} {xs ys : List Nat}

namespace Account

private theorem step (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s)
    (sep : SeparateChanges N (N.dag.batch s)) (seen : SeesRemoval N x (N.dag.batch s))
    (source : ∀ i ∈ N.dag.batch s, Account N all x (N.materialize (N.dag.past i)))
    (eq : (N.dag.batch s).sort = xs ++ i :: ys) :
    let t := Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)
    let M := addedUsers (N.payload s)
    Account N all x (sweep M t) → Account N all x (sweep M (Batch.applyOne t (N.msg i))) := by
  intro t M h
  obtain ⟨hi, _, before⟩ := sorted_prefix eq
  have mem := N.dag.batch_sub s hi
  have hall := sub mem
  have past := (closed i mem).trans sub
  cases he : N.msg i with
  | add y p =>
    rw [Batch.applyOne]
    split
    · rw [sweep.add]
      exact h.add _ _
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
    obtain ⟨exp, out, safe⟩ := sep.prefix honest sub closed eq (by rw [Network.isUpdate, he])
    exact h.splice_expansion sender dst exp (safe x seen) mark (fun e ↦ absent (out u e))
      (materialize_fits _ _).perfect (materialize_space _ _)
      ((materialize_fits _ _).pass _).perfect idx.unique member len

theorem fork (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (hf : N.dag.Fork s)
    (prev : Account N all x (N.materialize (N.dag.prior s)))
    (source : ∀ i ∈ N.dag.batch s, Account N all x (N.materialize (N.dag.past i)))
    (sep : SeparateChanges N (N.dag.batch s)) (seen : SeesRemoval N x (N.dag.batch s)) :
    Account N all x (N.materialize s) := by
  let t := N.materialize (N.dag.prior s)
  let M := addedUsers (N.payload s)
  have pass (xs ys : List Nat) (eq : (N.dag.batch s).sort = xs ++ ys)
      (acc : Account N all x (sweep M (Batch.pass t (xs.map N.msg)))) :
      Account N all x (sweep M (Batch.pass t (N.payload s))) := by
    induction ys generalizing xs with
    | nil => simpa only [Network.payload, eq, List.append_nil] using acc
    | cons i ys ih =>
      apply ih (xs ++ [i]) (by simpa only [List.append_assoc, List.singleton_append] using eq)
      simpa only [List.map_append, List.map_singleton, Batch.pass, List.foldl_append,
        List.foldl_cons, List.foldl_nil] using step honest fresh sub closed sep seen source eq acc
  have idx : Indexed N all (Batch.pass t (N.payload s)) := by
    apply (materialize_indexed honest ((N.dag.prior_lt hf.1).1.trans sub)).pass
    intro a ha
    obtain ⟨j, hj, rfl⟩ := N.mem_payload.mp ha
    exact ⟨j, sub (N.dag.batch_sub s hj), rfl⟩
  rw [Network.at_fork hf, sweep.merge idx.unique]
  exact ((pass [] _ rfl (prev.swept _)).reblank _).finish

theorem from_barrier (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (bar : Barrier N.dag b s)
    (base : Account N all x (N.materialize b))
    (sep : SeparateChanges N (s \ b)) (seen : SeesRemoval N x (s \ b)) :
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
        (sep.subset inc) (seen.subset inc)
    by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
    · obtain ⟨i, hi, he⟩ := event
      have mem : i ∈ N.dag.batch s := by rw [he, N.dag.batch_event]; simp
      rw [he]
      exact (prev _ mem).next honest fresh (sub hi) ((closed i hi).trans sub)
    have hf : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
    have lt := N.dag.prior_lt hs
    have inc := Finset.sdiff_subset_sdiff_left b lt.1
    exact fork honest fresh sub closed hf
      (ih _ lt (lt.1.trans sub) (N.dag.prior_closed closed) (bar.restrict (bar.le_prior eq) lt.1)
        (sep.subset inc) (seen.subset inc))
      prev (sep.subset (bar.batch_sub eq)) (seen.subset (bar.batch_sub eq))

theorem materialize (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (sep : SeparateChanges N s)
    (seen : SeesRemoval N x s) : Account N all x (N.materialize s) := by
  have bar : Barrier N.dag ∅ s := ⟨Finset.empty_subset _, fun _ _ _ ↦ Finset.empty_subset _⟩
  exact from_barrier honest fresh sub closed bar
    (by rw [Network.start]; exact blank (by trivial) (by trivial))
    (by simpa using sep) (by simpa using seen)

end Account

variable {c κ ctr : Nat} {qs : List (Query U)} {a u : U} {τ : Tape P}

theorem other_groups_isolated (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (fresh : Fresh N ops all) (hi : c ∈ all) (up : ops c = .update u τ)
    (positions : SenderPositions N all (N.dag.atEvent c)) :
    ¬ Knows (broadcasts N all) (OtherGroup N all c)
      (τ.key (N.materialize (N.dag.past c)).depth) := by
  intro known
  have sub := N.dag.event_subset closed hi
  have layer := (head_layer hi honest up).1
  have target := layer.internal (show c ∈ N.dag.atEvent c from Finset.mem_insert_self ..)
  have seeds (z) (hz : OtherGroup N all c z) :
      Registered N all z ∨ Internal (broadcasts N all) z ∧ IsGroup N all z := by
    obtain ⟨inner, group, _⟩ := fresh.others hi layer hz
    exact .inr ⟨inner, group⟩
  rcases known.historical sub (N.dag.event_closed c) honest fresh positions seeds target with
    other | ⟨i, mem, _, x, p, key, other⟩
  · exact (fresh.others hi layer other).2.2 rfl
  · have reg := (materialize_provenance (N := N)
      ((N.dag.event_subset (N.dag.event_closed c) mem).trans sub)).key key
    exact fresh.different.separate _ reg (fresh.others hi layer other).1

theorem BeePred.symbolic_by_account (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (positions : SenderPositions N all (N.dag.atEvent c))
    (account : ∀ x seen, Query.compromise x seen ∈ qs →
      Account N all x (N.materialize (N.dag.atEvent c))) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) := by
  intro known
  obtain ⟨p, ex | other, path⟩ := knows_iff.mp known
  · obtain ⟨x, seen, hx, kept⟩ := ex
    obtain ⟨n, hn, he⟩ := List.mem_filterMap.mp kept
    have own : HasPersonal N all x p :=
      ⟨n, issued_subset N x (snap.subset _ _ hx) (issued_of_kept hn), he⟩
    have sub := N.dag.event_subset closed hi
    have idx := materialize_indexed honest sub
    have root := (head_layer hi honest up).2
    have key := (account _ _ hx).back idx fresh own (by simp [Tree.resolve_of_root root]) path
    exact safe.archive_separation snap fresh.personal hc sub (fun j hj ↦ honest j (sub hj))
      ⟨x, seen, hx, kept⟩ x key
  · exact other_groups_isolated closed honest fresh hi up positions (knows_iff.mpr ⟨p, other, path⟩)

theorem BeePred.symbolic_accounts (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (sep : SeparateChanges N (N.dag.past c))
    (seen : ∀ x s, Query.compromise x s ∈ qs → SeesRemoval N x (N.dag.past c)) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) := by
  apply safe.symbolic_by_account snap closed honest fresh hc hi up
    (sep.retains.positions hi closed honest fresh)
  intro x s hx
  exact (Account.materialize honest fresh (closed _ hi) (N.dag.past_closed _) sep
    (seen x s hx)).next honest fresh hi (closed _ hi)

end Proofs.BeeKEM.Security
