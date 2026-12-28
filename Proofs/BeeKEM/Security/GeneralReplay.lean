module

public import Proofs.BeeKEM.Security.GeneralSplice

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {t : Tree U P} {N : Network U P}
  {K : Keys P} {ops : Nat → Action U P} {s all : View} {i n : Nat}
  {u : U} {m : Patch P} {ds : List P.PK}

omit [DecidableEq U] in
theorem Fits.space (h : Fits t n) : t.space = true := by
  apply (capacity h.perfect).2.mpr
  rw [h.height]
  exact Nat.le_pow_clog (by decide) _

theorem splice_of_absent (absent : t.key u = none) (m : Patch P) (ds : List P.PK) :
    t.splice u m ds = t := by
  cases t with
  | node =>
    obtain ⟨hl, hr⟩ := Tree.none_children absent
    simp [Tree.splice, hl, hr]
  | leaf => simp [Tree.key] at absent; simp [Tree.splice, absent]
  | _ => rfl

theorem update_shape (honest : N.Honest K ops all) (hi : i ∈ all)
    (he : N.msg i = .update u m ds) :
    let b := N.materialize (N.dag.past i)
    b.Member u ∧ m.layers.length = b.depth := by
  obtain ⟨enabled, send⟩ := honest _ hi
  rw [he] at send
  cases ha : ops i with
  | update x τ =>
    rw [ha] at enabled send
    rw [Action.send] at send
    cases send
    exact ⟨enabled, Tree.plan_length (materialize_fits _ _).perfect _⟩
  | _ => simp [ha, Action.send] at send

def AlignedAt (N : Network U P) (i : Nat) (t : Tree U P) : Prop :=
  ∀ u m ds, N.msg i = .update u m ds → t.key u ≠ none →
    (seats (N.materialize (N.dag.past i))).Keeps (seats t)

def ReplayAligned (N : Network U P) (t : Tree U P) : List Nat → Prop
  | [] => True
  | i :: is => AlignedAt N i t ∧ ReplayAligned N (Batch.applyOne t (N.msg i)) is

def AlignedViews (N : Network U P) (s : View) : Prop :=
  ∀ v ⊆ s, N.dag.Closed v → N.dag.Fork v →
    ReplayAligned N (N.materialize (N.dag.prior v)) (N.dag.batch v).sort

theorem AlignedViews.subset (h : AlignedViews N all) (sub : s ⊆ all) : AlignedViews N s :=
  fun v hv ↦ h v (hv.trans sub)

theorem Checked.replay_one (h : Checked N all t) (idx : Indexed N all t) (fit : Fits t n)
    (honest : N.Honest K ops all) (fresh : Fresh N ops all) (hi : i ∈ all)
    (past : N.dag.past i ⊆ all) (align : AlignedAt N i t)
    (source : ∀ u m ds, N.msg i = .update u m ds →
      Checked N all (N.materialize (N.dag.past i))) :
    Checked N all (Batch.applyOne t (N.msg i)) := by
  cases he : N.msg i with
  | add x p =>
    rw [Batch.applyOne]
    split
    · exact h.add fit.space ‹_› (registered_fresh (x := x) hi (by rw [he, Message.fresh]))
    · exact h
  | remove => exact h.remove _
  | update x m ds =>
    rw [Batch.applyOne]
    by_cases absent : t.key x = none
    · rw [splice_of_absent absent]
      exact h
    have keep := align x m ds he absent
    have src := materialize_indexed honest (s := N.dag.atEvent i) (Finset.insert_subset hi past)
    have sender := checked_next honest fresh hi (source x m ds he)
    rw [Network.at_event, he, Message.apply] at src sender
    have dst := idx.one hi
    rw [he, Batch.applyOne] at dst
    obtain ⟨member, length⟩ := update_shape honest hi he
    have tail := fresh.subgroup hi
    rw [he] at tail
    exact ⟨dst.unique,
      h.origins.splice_from fresh src sender.origins dst keep (materialize_fits _ _).perfect
        fit.perfect h.unique member length,
      h.roots.splice fit.perfect (length.trans keep.depth) tail _ _⟩

theorem Checked.replay (h : Checked N all t) (idx : Indexed N all t) (fit : Fits t n)
    (honest : N.Honest K ops all) (fresh : Fresh N ops all) {is : List Nat}
    (seen : ∀ i ∈ is, i ∈ all ∧ N.dag.past i ⊆ all)
    (align : ReplayAligned N t is)
    (source : ∀ i ∈ is, ∀ u m ds, N.msg i = .update u m ds →
      Checked N all (N.materialize (N.dag.past i))) :
    Checked N all (Batch.pass t (is.map N.msg)) := by
  induction is generalizing t n with
  | nil => exact h
  | cons i is ih =>
    obtain ⟨hi, past⟩ := seen i (List.mem_cons_self ..)
    have next := h.replay_one idx fit honest fresh hi past align.1 (source i (List.mem_cons_self ..))
    exact ih next (idx.one hi) (fit.one _) (fun j hj ↦ seen j (List.mem_cons_of_mem _ hj))
      align.2 (fun j hj ↦ source j (List.mem_cons_of_mem _ hj))

theorem checked_fork_aligned (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (hf : N.dag.Fork s)
    (prev : Checked N all (N.materialize (N.dag.prior s)))
    (source : ∀ i ∈ N.dag.batch s, ∀ u m ds, N.msg i = .update u m ds →
      Checked N all (N.materialize (N.dag.past i)))
    (align : ReplayAligned N (N.materialize (N.dag.prior s)) (N.dag.batch s).sort) :
    Checked N all (N.materialize s) := by
  rw [Network.at_fork hf]
  apply Checked.of_pass
  have idx := materialize_indexed honest ((N.dag.prior_lt hf.1).1.trans sub)
  apply prev.replay idx (materialize_fits _ _) honest fresh _ align
  · exact fun i hi ↦ source i ((Finset.mem_sort _).mp hi)
  · intro i hi
    have mem := N.dag.batch_sub s ((Finset.mem_sort _).mp hi)
    exact ⟨sub mem, (closed i mem).trans sub⟩

theorem checked_aligned (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (aligned : AlignedViews N s) :
    Checked N all (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have prev (i) (hi : i ∈ s) : Checked N all (N.materialize (N.dag.past i)) :=
        ih _ (N.dag.past_lt closed hi) ((closed _ hi).trans sub) (N.dag.past_closed _)
          (aligned.subset (closed _ hi))
      by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
      · obtain ⟨i, hi, eq⟩ := event
        rw [eq]
        exact checked_next honest fresh (sub hi) (prev _ hi)
      have fork : N.dag.Fork s := ⟨hs, fun j hj eq ↦ event ⟨j, hj, eq⟩⟩
      have lt := N.dag.prior_lt hs
      exact checked_fork_aligned honest fresh sub closed fork
        (ih _ lt (lt.1.trans sub) (N.dag.prior_closed closed) (aligned.subset lt.1))
        (fun i hi _ _ _ _ ↦ prev i (N.dag.batch_sub s hi))
        (aligned _ (Finset.Subset.refl _) closed fork)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact checked_start _ _

theorem BeePred.symbolic_aligned {c κ ctr : Nat} {qs : List (Query U)} {a : U} {τ : Tape P}
    (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (aligned : AlignedViews N (N.dag.past c)) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) :=
  safe.symbolic snap closed honest fresh hc hi up (checked_next honest fresh hi
    (checked_aligned honest fresh (closed _ hi) (N.dag.past_closed _) aligned))

end Proofs.BeeKEM.Security
