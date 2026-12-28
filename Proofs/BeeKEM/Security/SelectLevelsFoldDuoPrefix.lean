module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoSelective

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

theorem stay {ms : List (Message U P)}
    (only : ∀ z ∈ ms, Fixed u z) :
    (Batch.pass t ms).key u = none ↔ t.key u = none := by
  induction ms generalizing t with
  | nil => exact Iff.rfl
  | cons z ms ih =>
    change (Batch.pass (Batch.applyOne t z) ms).key u = none ↔ _
    rw [ih (fun w hw ↦ only w (List.mem_cons_of_mem _ hw))]
    have single := only z List.mem_cons_self
    cases z with
    | add y =>
      have ne : u ≠ y := single.1
      rw [Batch.applyOne]
      split
      · rw [Tree.key_add _ _ _ _ ‹_›,ite_eq_right ne]
      · exact Iff.rfl
    | remove y =>
      have ne : u ≠ y := single.2
      rw [Batch.applyOne,Tree.key_remove,ite_eq_right ne]
    | update => exact Tree.key_splice_none ..

theorem to_prefix {M : Finset U} (honest : N.Honest K ops all) (sub : s ⊆ all) (closed : N.dag.Closed s)
    (eq : (N.dag.batch s).sort = xs ++ i :: ys)
    (only : ∀ j ∈ xs, Fixed u (N.msg j))
    (skip : ∀ j ∈ xs, j ∉ N.dag.past i →
      MaySkip N M x (fun a ↦ decide (a ∈ N.dag.past i)) xs j)
    (live : (Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)).key u ≠ none)
    (near : Together u x d (N.materialize (N.dag.past i))) :
    Shared M u x d (Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)) := by
  obtain ⟨hi,sorted,before⟩ := sorted_prefix eq
  have mem := N.dag.batch_sub s hi
  have past := closed i mem
  have bar := (Barrier.split_of_nonempty N.dag (show s.Nonempty from ⟨_,mem⟩)).past closed
    (i := i) (by rwa [prior_diff_batch])
  let v := N.dag.past i \ N.dag.prior s
  let b := N.materialize (N.dag.prior s)
  have inc (j) (hj : j ∈ v) : j ∈ xs := by
    obtain ⟨hp,out⟩ := Finset.mem_sdiff.mp hj
    exact (before _).mpr ⟨by rw [← prior_diff_batch]; exact Finset.mem_sdiff.mpr ⟨past hp,out⟩,
      N.dag.ranked hp⟩
  have single (z) (hz : z ∈ xs.map N.msg) : Fixed u z := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact only j hj
  have base : b.key u ≠ none := mt (stay single).mpr live
  have tracked := compare_history honest (past.trans sub) bar base
    (fun j hj ↦ only j (inc j hj)) d
  let keep := fun j ↦ decide (j ∈ N.dag.past i)
  have filt : v.sort = xs.filter keep := by
    apply List.SortedLT.eq_of_mem_iff v.sortedLT_sort
    · exact List.sortedLT_iff_pairwise.mpr (sorted.pairwise.filter _)
    intro j
    simp only [keep,List.mem_filter,Finset.mem_sort,decide_eq_true_eq]
    refine ⟨fun h ↦ ⟨inc _ h,(Finset.mem_sdiff.mp h).1⟩,?_⟩
    rintro ⟨hj,hp⟩
    have hb := ((before _).mp hj).1
    rw [← prior_diff_batch] at hb
    exact Finset.mem_sdiff.mpr ⟨hp,(Finset.mem_sdiff.mp hb).2⟩
  have ready := ready_at honest (bar.sub.trans (past.trans sub)) base
  apply filtered_for (keep := keep) ready sorted only
    (fun j hj no ↦ skip _ hj (of_decide_eq_false no))
  rw [← filt]
  have one (z) (hz : z ∈ v.sort.map N.msg) : Fixed u z := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact only _ (inc j ((Finset.mem_sort _).mp hj))
  change (layout u d (Batch.pass b (v.sort.map N.msg)) x).near
  rw [(ready.pass one d).2]
  exact (tracked.2 x).near near

end Proofs.BeeKEM.Security.Proximity
