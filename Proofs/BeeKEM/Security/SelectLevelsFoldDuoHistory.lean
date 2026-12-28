module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoMerge

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

theorem ready_at (honest : N.Honest K ops all) (sub : s ⊆ all)
    (live : (N.materialize s).key u ≠ none) : Ready u (N.materialize s) :=
  ⟨⟨_,materialize_fits _ _⟩,Packed.materialize honest sub,(materialize_indexed honest sub).unique,live⟩

theorem compare_history (honest : N.Honest K ops all) (sub : s ⊆ all)
    (bar : Barrier N.dag v s)
    (base : (N.materialize v).key u ≠ none)
    (only : ∀ j ∈ s \ v, Fixed u (N.msg j)) (d : Nat) :
    (N.materialize s).key u ≠ none ∧
    Layout.Before (layout u d (N.materialize s))
      (Layout.pass (layout u d (N.materialize v)) ((s \ v).sort.map N.msg)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : s = v
    · subst s
      rw [Finset.sdiff_self,Finset.sort_empty,List.map_nil]
      exact ⟨base,Layout.Before.refl _⟩
    have hs : s.Nonempty := (Finset.sdiff_nonempty.mpr
      (show ¬ s ⊆ v from fun le ↦ eq (Finset.Subset.antisymm le bar.sub))).mono Finset.sdiff_subset
    have lt := N.dag.prior_lt hs
    obtain ⟨live,prev⟩ := ih _ lt (lt.1.trans sub) (bar.restrict (bar.le_prior eq) lt.1)
      (fun j hj ↦ only j (Finset.sdiff_subset_sdiff_left v lt.1 hj))
    have ready := ready_at honest (lt.1.trans sub) live
    have single : ∀ z ∈ N.payload s, Fixed u z := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := N.mem_payload.mp hz
      exact only _ (bar.batch_sub eq hj)
    have step : (N.materialize s).key u ≠ none ∧
        Layout.Before (layout u d (N.materialize s))
          (Layout.pass (layout u d (N.materialize (N.dag.prior s))) (N.payload s)) := by
      by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
      · obtain ⟨i,hi,he⟩ := event
        obtain ⟨act,send⟩ := honest _ (sub hi)
        have same : N.materialize s = Batch.pass (N.materialize (N.dag.prior s)) (N.payload s) := by
          rw [he,Network.at_event,N.dag.prior_event,Network.payload,N.dag.batch_event,
            Finset.sort_singleton,List.map_singleton,Batch.pass,List.foldl_cons,List.foldl_nil,
            send,Action.apply_send,Action.applyOne_send (materialize_fits _ _).perfect act]
        obtain ⟨after,atEnd⟩ := ready.pass single d
        rw [same,atEnd]
        exact ⟨after.live,Layout.Before.refl _⟩
      · have fork : N.dag.Fork s := ⟨hs,fun i hi he ↦ event ⟨i,hi,he⟩⟩
        rw [Network.at_fork fork]
        exact ready.merge single N.initial d
    rw [bar.split_sort eq,List.map_append,Layout.pass,List.foldl_append]
    exact ⟨step.1,step.2.trans (prev.pass (N.payload s))⟩

end Proofs.BeeKEM.Security.Proximity
