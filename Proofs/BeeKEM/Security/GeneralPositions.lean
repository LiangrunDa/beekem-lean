module

public import Proofs.BeeKEM.Security.GeneralHeight
public import Proofs.BeeKEM.Security.GeneralLocal

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {N : Network U P} {K : Keys P} {ops : Nat → Action U P}
  {s all : View} {i d : Nat} {t : Tree U P} {M : Finset U} {u : U} {m : Patch P}
  {group : P.PK → Prop}

def RetainsNew (N : Network U P) (s : View) : Prop :=
  ∀ i ∈ s, N.isUpdate i = true → ∀ j ∈ s, ∀ k ∈ s, j < k → k < i →
    ∀ x, (N.msg j).Adds x → ¬ (N.msg k).Removes x

theorem RetainsNew.subset (h : RetainsNew N all) (sub : s ⊆ all) : RetainsNew N s :=
  fun i hi up j hj k hk ↦ h i (sub hi) up j (sub hj) k (sub hk)

variable [DecidableEq U]

theorem FilledLeft.height (h : FilledLeft M d t) {n : Nat} (le : d ≤ n) : FilledLeft M n t := by
  induction t with
  | node _ _ _ il _ =>
    intro lt
    obtain ⟨a, b, c⟩ := h (le.trans lt)
    exact ⟨a, b, il c⟩
  | _ => trivial

def GuardedHeight (N : Network U P) (s : View) : Prop :=
  ∀ xs i ys, (N.dag.batch s).sort = xs ++ i :: ys → N.isUpdate i = true →
    FilledLeft (addedUsers (N.payload s)) (N.materialize (N.dag.past i)).depth
      (Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg))

theorem RetainsNew.guarded (keep : RetainsNew N (N.dag.batch s)) (closed : N.dag.Closed s) :
    GuardedHeight N s := by
  intro xs i ys eq up
  obtain ⟨hi, sorted, before⟩ := sorted_prefix eq
  have mem := N.dag.batch_sub s hi
  have bar := (Barrier.split_of_nonempty N.dag (show s.Nonempty from ⟨_, mem⟩)).past closed
    (i := i) (by rwa [prior_diff_batch])
  have ordered : (xs.map N.msg).Pairwise (fun a b ↦ ∀ x, a.Adds x → ¬ b.Removes x) := by
    rw [List.pairwise_map]
    apply sorted.pairwise.imp_of_mem
    intro j k hj hk lt
    exact keep _ hi up j ((before j).mp hj).1 k ((before k).mp hk).1 lt ((before k).mp hk).2
  have start := FilledLeft.start ∅ (N.materialize (N.dag.prior s))
  have step := start.pass (materialize_fits _ _) (by simp) ordered
  apply (step.height (Barrier.depth_le (N := N) bar)).mono
  rw [Finset.empty_union]
  apply addedUsers_mono
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  exact N.mem_payload.mpr ⟨j, ((before j).mp hj).1, rfl⟩

namespace NoRootBelow

theorem splice_long (h : NoRootBelow group t) (perfect : t.Perfect)
    (len : t.depth ≤ m.layers.length) (tail : ∀ v ∈ m.layers.tail, ¬ group v.pk)
    (u : U) (ds : List P.PK) : NoRootBelow group (t.splice u m ds) := by
  obtain ⟨q, layers⟩ := m
  induction layers with
  | nil => exact h.splice_empty u q ds
  | cons v vs ih =>
    rcases len.eq_or_lt with eq | lt
    · exact h.splice perfect eq.symm tail _ _
    · have le : t.depth ≤ vs.length := Nat.le_of_lt_succ lt
      rw [Tree.splice_cons perfect v (m := ⟨q, vs⟩) le]
      exact ih le fun a ha ↦ tail a (List.mem_of_mem_tail ha)

theorem splice_guarded (h : NoRootBelow group (Security.sweep M t)) (perfect : t.Perfect)
    (guard : FilledLeft M m.layers.length t) (tail : ∀ v ∈ m.layers.tail, ¬ group v.pk)
    (u : U) (ds : List P.PK) :
    NoRootBelow group (Security.sweep M (t.splice u m ds)) := by
  by_cases tag : u ∈ M
  · rw [Security.sweep.splice_marked tag]
    exact h.splice_empty _ _ _
  induction t with
  | node l r w il _ =>
    by_cases tall : m.layers.length ≤ l.depth
    · obtain ⟨mark, out, left⟩ := guard tall
      have prev : NoRootBelow group (Security.sweep M l) :=
        of_absent fun p hp ↦ (h p hp).1
      have next := il prev perfect.1 left
      have dirty : marked M (l.splice u m ds) = true := by simpa only [marked.splice] using mark
      have touch : (marked M (l.splice u m ds) || marked M r) = true := by simp [dirty]
      simp only [Tree.splice, out u tag, ↓reduceIte]
      split
      · exact h
      · rw [Security.sweep.merge_dirty touch]
        exact fun p hp ↦ ⟨next.marked_absent dirty p hp, (h p hp).2⟩
    · have le : (Security.sweep M (l.node r w)).depth ≤ m.layers.length := by
        rw [Security.sweep.depth, Tree.depth]
        exact Nat.lt_of_not_ge tall
      rw [← Security.sweep.splice_twice]
      exact (h.splice_long (Security.sweep.perfect perfect _) le tail u ds).sweep _
  | leaf => rw [Tree.splice]; split <;> trivial
  | _ => trivial

theorem reblank (h : NoRootBelow group t) (xs : List U) :
    NoRootBelow group (Batch.reblank t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x _ ih => exact ih (h.remove x)

end NoRootBelow

theorem roots_fork (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (fork : N.dag.Fork s)
    (prev : NoRootBelow (IsGroup N all) (N.materialize (N.dag.prior s)))
    (guard : GuardedHeight N s) : NoRootBelow (IsGroup N all) (N.materialize s) := by
  let t := N.materialize (N.dag.prior s)
  let M := addedUsers (N.payload s)
  have pass (xs ys : List Nat) (eq : (N.dag.batch s).sort = xs ++ ys)
      (h : NoRootBelow (IsGroup N all) (sweep M (Batch.pass t (xs.map N.msg)))) :
      NoRootBelow (IsGroup N all) (sweep M (Batch.pass t (N.payload s))) := by
    induction ys generalizing xs with
    | nil => simpa only [Network.payload, eq, List.append_nil] using h
    | cons i ys ih =>
      apply ih (xs ++ [i]) (by simpa only [List.append_assoc, List.singleton_append] using eq)
      let a := Batch.pass t (xs.map N.msg)
      have fit := (materialize_fits N (N.dag.prior s)).pass (xs.map N.msg)
      rw [List.map_append, List.map_singleton, Batch.pass, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      change NoRootBelow _ (sweep M (Batch.applyOne a (N.msg i)))
      cases he : N.msg i with
      | add x p =>
        rw [Batch.applyOne]
        split
        · rw [sweep.add]
          exact h.add (by simpa only [sweep.space] using fit.space) _ _
        · exact h
      | remove x ds =>
        rw [Batch.applyOne, sweep.remove]
        exact h.remove x
      | update u m ds =>
        have hi := sub (N.dag.batch_sub s (sorted_prefix eq).1)
        have cover := guard xs i ys eq (by rw [Network.isUpdate, he])
        rw [← (update_shape honest hi he).2] at cover
        have tail := fresh.subgroup hi
        rw [he] at tail
        exact h.splice_guarded fit.perfect cover tail u ds
  have idx : Indexed N all (Batch.pass t (N.payload s)) := by
    apply (materialize_indexed honest ((N.dag.prior_lt fork.1).1.trans sub)).pass
    intro a ha
    obtain ⟨j, hj, rfl⟩ := N.mem_payload.mp ha
    exact ⟨j, sub (N.dag.batch_sub s hj), rfl⟩
  rw [Network.at_fork fork, sweep.merge idx.unique]
  exact ((pass [] _ rfl (prev.sweep _)).reblank _).finish

def GuardedBatches (N : Network U P) (s : View) : Prop :=
  ∀ j : Nat, let v := N.dag.prior^[j] s
             N.dag.Fork v → GuardedHeight N v

theorem GuardedBatches.prior (h : GuardedBatches N s) : GuardedBatches N (N.dag.prior s) :=
  fun j ↦ h (j + 1)

theorem RetainsNew.batches (h : RetainsNew N s) (closed : N.dag.Closed s) :
    GuardedBatches N s := by
  intro j
  have prev : N.dag.prior^[j] s ⊆ s ∧ N.dag.Closed (N.dag.prior^[j] s) := by
    induction j with
    | zero => exact ⟨Finset.Subset.refl _, closed⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(Finset.filter_subset _ _).trans ih.1, N.dag.prior_closed ih.2⟩
  exact fun _ ↦ (h.subset ((N.dag.batch_sub _).trans prev.1)).guarded prev.2

theorem materialize_roots (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (guard : GuardedBatches N s) :
    NoRootBelow (IsGroup N all) (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := N.dag.prior_lt hs
      have prev := ih _ lt (lt.1.trans sub) guard.prior
      by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
      · obtain ⟨i, hi, eq⟩ := event
        rw [eq, N.dag.prior_event] at prev
        obtain ⟨_, send⟩ := honest _ (sub hi)
        rw [eq, Network.at_event, send, Action.apply_send]
        apply prev.next (materialize_space _ _)
        rw [← send]
        exact fresh.subgroup (sub hi)
      have fork : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
      exact roots_fork honest fresh sub fork prev (guard 0 fork)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact (checked_start _ _).roots

theorem checked_counts (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (guard : GuardedBatches N s)
    (counts : PublicCheck.counts (PublicCheck.issued N all) (N.materialize s) = true) :
    Checked N all (N.materialize s) := by
  have idx := materialize_indexed honest sub
  exact ⟨idx.unique, (PublicCheck.counts_iff idx).mp counts, materialize_roots honest fresh sub guard⟩

theorem BeePred.symbolic_counts {c κ ctr : Nat} {qs : List (Query U)} {a : U} {τ : Tape P}
    (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (guard : GuardedBatches N (N.dag.past c))
    (counts : PublicCheck.counts (PublicCheck.issued N all)
      (N.materialize (N.dag.atEvent c)) = true) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) := by
  apply safe.symbolic snap closed honest fresh hc hi up
  have idx := materialize_indexed honest (N.dag.event_subset closed hi)
  refine ⟨idx.unique, (PublicCheck.counts_iff idx).mp counts, ?_⟩
  have prev := materialize_roots honest fresh (closed _ hi) guard
  obtain ⟨_, send⟩ := honest _ hi
  rw [Network.at_event, send, Action.apply_send]
  exact prev.next (materialize_space _ _) (by rw [← send]; exact fresh.subgroup hi)

end Proofs.BeeKEM.Security
