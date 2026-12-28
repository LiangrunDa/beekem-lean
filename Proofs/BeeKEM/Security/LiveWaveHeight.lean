module

public import Proofs.BeeKEM.Security.LiveWave

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave

variable {U : Type} {P : Suite} [DecidableEq U] (t : Tree U P)
    {ms : List (Message U P)} {N : Network U P} {v s : View}

theorem apply_occupied {msg : Message U P} (ok : msg.added = none) :
    occupied (msg.apply t) = occupied t := by
  cases msg with
  | add => contradiction
  | remove => exact occupied_remove _ _
  | update => exact occupied_install _ _ _

theorem one_occupied {msg : Message U P} (ok : msg.added = none) :
    occupied (Batch.applyOne t msg) = occupied t := by
  cases msg with
  | add => contradiction
  | remove => exact occupied_remove _ _
  | update => exact occupied_splice _ _ _ _

theorem pass_occupied (ok : ∀ msg ∈ ms, msg.added = none) :
    occupied (Batch.pass t ms) = occupied t := by
  induction ms generalizing t with
  | nil => rfl
  | cons msg ms ih =>
    exact (ih (Batch.applyOne t msg) (fun _ h ↦ ok _ (List.mem_cons_of_mem _ h))).trans
      (one_occupied t (ok msg List.mem_cons_self))

theorem reorder_occupied (xs : List U) : occupied (Batch.reorder t xs) = occupied t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    apply (ih (Batch.reinsert t x)).trans
    unfold Batch.reinsert
    split
    · rfl
    · exact occupied_splice _ _ _ _

theorem reblank_occupied (xs : List U) : occupied (Batch.reblank t xs) = occupied t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact (ih (t.removeMember x)).trans (occupied_remove t x)

omit [DecidableEq U] in
theorem finish_occupied : occupied (Batch.finish t) = occupied t := by
  unfold Batch.finish
  split <;> rfl

theorem merge_occupied (ok : ∀ msg ∈ ms, msg.added = none) :
    occupied (Batch.merge t ms) = occupied t := by
  simp only [Batch.merge, finish_occupied, reblank_occupied, reorder_occupied, pass_occupied _ ok]

def After (N : Network U P) (v s : View) : Prop :=
  ∀ e ∈ s, e ∉ v → v ⊆ N.dag.past e ∧ (N.msg e).added = none

namespace After

variable (h : After N v s)
include h

omit [DecidableEq U] in
theorem split {e : Nat} (more : (s \ v).Nonempty) (he : e ∈ v) : e < N.dag.cut s := by
  let i := (s \ v).min' more
  have hi : i ∈ s \ v := Finset.min'_mem _ _
  obtain ⟨mem, extra⟩ := Finset.mem_sdiff.mp hi
  have early (b : Nat) (hb : b ∈ v) : b < i := N.dag.ranked ((h i mem extra).1 hb)
  have cut : i ∈ N.dag.cuts s := by
    apply Finset.mem_filter.mpr
    refine ⟨mem, ?_⟩
    intro a ha b hb lo le
    have old : a ∈ v := by
      by_contra ne
      exact lo.not_ge (Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨ha, ne⟩))
    exact (h b hb (fun hv ↦ le.not_gt (early b hv))).1 old
  rw [DAG.cut, dite_eq_left (show s.Nonempty from ⟨i, mem⟩)]
  exact (early e he).trans_le (Finset.le_max' _ _ cut)

theorem occupied_eq (sub : v ⊆ s) :
    occupied (N.materialize s) = occupied (N.materialize v) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases more : (s \ v).Nonempty
    · obtain ⟨i, hi⟩ := more
      have pos : s.Nonempty := ⟨i, (Finset.mem_sdiff.mp hi).1⟩
      have small := N.dag.prior_lt pos
      have early (e : Nat) (he : e ∈ v) := h.split (e := e) ⟨i, hi⟩ he
      have prev := ih _ small (fun _ he ↦ h _ (small.1 he))
        (fun {_} he ↦ Finset.mem_filter.mpr ⟨sub he, early _ he⟩)
      have later (e : Nat) (he : e ∈ N.dag.batch s) : (N.msg e).added = none := by
        obtain ⟨hs, le⟩ := Finset.mem_filter.mp he
        exact (h e hs (fun hv ↦ le.not_gt (early e hv))).2
      rw [Network.materialize, dite_eq_left pos]
      dsimp only
      split
      · have hit : N.dag.cut s ∈ s := (Finset.mem_filter.mp (N.dag.cut_mem pos)).1
        have last := later _ (Finset.mem_filter.mpr ⟨s.max'_mem pos, Finset.le_max' _ _ hit⟩)
        exact (apply_occupied _ last).trans prev
      · apply Eq.trans _ prev
        apply merge_occupied
        intro msg hm
        obtain ⟨i, hi, rfl⟩ := N.mem_payload.mp hm
        exact later i hi
    · have eq : s = v := Finset.Subset.antisymm (fun {i} hi ↦ by_contra
        fun ne ↦ more ⟨i, Finset.mem_sdiff.mpr ⟨hi, ne⟩⟩) sub
      rw [eq]

theorem depth (sub : v ⊆ s) :
    (N.materialize s).depth = Nat.clog 2 (occupied (N.materialize v) + 1) := by
  rw [(materialize_fits N s).height, h.occupied_eq sub]

end After
end Proofs.BeeKEM.Security.Live.Wave
