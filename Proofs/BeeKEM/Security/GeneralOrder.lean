module

public import Proofs.BeeKEM.Security.GeneralSkeleton

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {g : DAG} {b s all v : View} {i : Nat}

structure Barrier (g : DAG) (b s : View) : Prop where
  sub : b ⊆ s
  prior : ∀ i ∈ s, i ∉ b → b ⊆ g.past i

namespace Barrier

theorem restrict (h : Barrier g b s) (le : b ⊆ v) (inc : v ⊆ s) : Barrier g b v :=
  ⟨le, fun i hi ↦ h.prior i (inc hi)⟩

theorem past (h : Barrier g b s) (closed : g.Closed s) (hi : i ∈ s \ b) :
    Barrier g b (g.past i) := by
  obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp hi
  exact h.restrict (h.prior _ mem out) (closed _ mem)

theorem split_of_nonempty (g : DAG) (hs : s.Nonempty) : Barrier g (g.prior s) s := by
  refine ⟨(g.prior_lt hs).1, ?_⟩
  intro i hi out j hj
  exact g.before_batch hj (Finset.mem_filter.mpr ⟨hi, le_of_not_gt
    (fun lt ↦ out (Finset.mem_filter.mpr ⟨hi, lt⟩))⟩)

theorem le_prior (h : Barrier g b s) (ne : s ≠ b) : b ⊆ g.prior s := by
  have diff : (s \ b).Nonempty :=
    Finset.sdiff_nonempty.mpr fun le ↦ ne (Finset.Subset.antisymm le h.sub)
  let k := (s \ b).min' diff
  obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp ((s \ b).min'_mem diff)
  have before : ∀ j ∈ b, j < k := fun j hj ↦ g.ranked (h.prior _ mem out hj)
  have cut : k ∈ g.cuts s := by
    refine Finset.mem_filter.mpr ⟨mem, ?_⟩
    intro i hi j hj lt le
    have old : i ∈ b := by
      by_contra hn
      exact lt.not_ge (Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hi, hn⟩))
    exact h.prior j hj (fun e ↦ (before j e).not_ge le) old
  have hk : k ≤ g.cut s := by
    rw [DAG.cut, dite_eq_left (show s.Nonempty from ⟨_, mem⟩)]
    exact Finset.le_max' _ _ cut
  exact fun j hj ↦ Finset.mem_filter.mpr ⟨h.sub hj, (before _ hj).trans_le hk⟩

theorem batch_sub (h : Barrier g b s) (ne : s ≠ b) : g.batch s ⊆ s \ b := by
  intro j hj
  exact Finset.mem_sdiff.mpr ⟨g.batch_sub s hj, fun hb ↦
    g.not_past j (g.before_batch (h.le_prior ne hb) hj)⟩

theorem split_sort (h : Barrier g b s) (ne : s ≠ b) :
    (s \ b).sort = (g.prior s \ b).sort ++ (g.batch s).sort := by
  apply (s \ b).sortedLT_sort.eq_of_mem_iff
  · apply List.sortedLT_append.mpr
    refine ⟨Finset.sortedLT_sort _, Finset.sortedLT_sort _, ?_⟩
    intro i hi j hj
    exact g.ranked (g.before_batch (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hi)).1
      ((Finset.mem_sort _).mp hj))
  · intro i
    simp only [Finset.mem_sort, List.mem_append]
    constructor
    · intro hi
      obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp hi
      by_cases lt : i < g.cut s
      · exact .inl (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem, lt⟩, out⟩)
      · exact .inr (Finset.mem_filter.mpr ⟨mem, le_of_not_gt lt⟩)
    · rintro (hi | hi)
      · obtain ⟨hp, out⟩ := Finset.mem_sdiff.mp hi
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hp).1, out⟩
      · exact h.batch_sub ne hi

end Barrier

theorem prior_diff_batch (g : DAG) (s : View) : s \ g.prior s = g.batch s := by
  ext i
  simp [DAG.prior, DAG.batch]
  grind

variable {U : Type} {P : Suite} {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {xs ys : List Nat}

def Tracks (N : Network U P) (s : View) : Prop :=
  ∀ i ∈ s, N.isUpdate i = true →
    (∀ j ∈ s, j < i → N.isUpdate j = false → j ∈ N.dag.past i) ∧
      NoReadd N (s ∩ N.dag.past i)

theorem Tracks.subset (h : Tracks N all) (sub : s ⊆ all) : Tracks N s := by
  intro i hi hu
  obtain ⟨seen, keep⟩ := h i (sub hi) hu
  exact ⟨fun j hj ↦ seen j (sub hj), keep.subset (Finset.inter_subset_inter_right sub)⟩

theorem Tracks.prefix (h : Tracks N (s \ b)) (closed : N.dag.Closed s)
    (eq : (s \ b).sort = xs ++ i :: ys) (up : N.isUpdate i = true) :
    xs.filter (fun j ↦ !N.isUpdate j) =
      (N.dag.past i \ b).sort.filter (fun j ↦ !N.isUpdate j) := by
  have hi : i ∈ s \ b := (Finset.mem_sort (· ≤ ·)).mp (by simp [eq])
  have seen := (h _ hi up).1
  have pair := (s \ b).sortedLT_sort.pairwise
  rw [eq, List.pairwise_append, List.pairwise_cons] at pair
  apply List.SortedLT.eq_of_mem_iff
  · exact List.sortedLT_iff_pairwise.mpr (pair.1.filter _)
  · exact List.sortedLT_iff_pairwise.mpr ((N.dag.past i \ b).sortedLT_sort.pairwise.filter _)
  intro j
  simp only [List.mem_filter, Bool.not_eq_true', Finset.mem_sort]
  constructor
  · rintro ⟨hj, no⟩
    have jmem : j ∈ s \ b := (Finset.mem_sort (· ≤ ·)).mp (by simp [eq, hj])
    exact ⟨Finset.mem_sdiff.mpr ⟨seen j jmem (pair.2.2 j hj i (List.mem_cons_self ..)) no,
      (Finset.mem_sdiff.mp jmem).2⟩, no⟩
  · rintro ⟨hj, no⟩
    obtain ⟨before, out⟩ := Finset.mem_sdiff.mp hj
    have jmem : j ∈ (s \ b).sort := (Finset.mem_sort _).mpr (Finset.mem_sdiff.mpr
      ⟨closed _ (Finset.mem_sdiff.mp hi).1 before, out⟩)
    rw [eq, List.mem_append, List.mem_cons] at jmem
    refine ⟨jmem.resolve_right ?_, no⟩
    rintro (rfl | hy)
    · exact N.dag.not_past _ before
    · exact (N.dag.ranked before).not_gt (pair.2.1.1 j hy)

variable [DecidableEq U]

theorem skeleton.materialize (honest : N.Honest K ops all) (sub : s ⊆ all)
    (bar : Barrier N.dag b s) (stable : NoReadd N (s \ b)) (k : P.PK) :
    skeleton k (N.materialize s) =
      skeleton k (Batch.pass (N.materialize b) ((s \ b).sort.map N.msg)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : s = b
    · subst s
      simp [Batch.pass]
    have hs : s.Nonempty := (Finset.sdiff_nonempty.mpr
      (show ¬ s ⊆ b from fun le ↦ eq (Finset.Subset.antisymm le bar.sub))).mono Finset.sdiff_subset
    have lt := N.dag.prior_lt hs
    have prev := ih _ lt (lt.1.trans sub) (bar.restrict (bar.le_prior eq) lt.1)
      (stable.subset (Finset.sdiff_subset_sdiff_left b lt.1))
    have step : skeleton k (N.materialize s) =
        skeleton k (Batch.pass (N.materialize (N.dag.prior s)) ((N.dag.batch s).sort.map N.msg)) := by
      by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
      · obtain ⟨i, hi, he⟩ := event
        obtain ⟨act, send⟩ := honest _ (sub hi)
        rw [he, Network.at_event, N.dag.prior_event, N.dag.batch_event, Finset.sort_singleton,
          List.map_singleton, Batch.pass, List.foldl_cons, List.foldl_nil, send, Action.apply_send,
          Action.applyOne_send (materialize_fits _ _).perfect act]
      · have fork : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
        rw [Network.at_fork fork]
        exact merge_sort k (materialize_fits _ _) (stable.subset (bar.batch_sub eq))
    rw [step, bar.split_sort eq, List.map_append, Batch.pass, Batch.pass, List.foldl_append]
    exact pass prev _

end Proofs.BeeKEM.Security
