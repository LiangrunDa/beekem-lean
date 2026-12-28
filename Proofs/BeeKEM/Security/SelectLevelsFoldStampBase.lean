module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoHit

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View} {i j k : Nat}
    {xs ys : List Nat} {q : P.PK}

open Finset

omit [DecidableEq U] in
theorem rotates_of_fresh (new : (N.msg i).fresh = some (x,p))
    (old : ¬ (N.msg i).Adds x) : (N.msg i).Rotates x := by
  cases e : N.msg i <;> simp [e,Message.fresh,Message.Adds,Message.Rotates] at new old ⊢
  · exact (old new.1.symm).elim
  · exact new.1.symm

theorem previous_key (honest : N.Honest K ops all) (sub : s ⊆ all)
    (bar : Barrier N.dag v s)
    (old : ∀ j ∈ s \ v, ¬ (N.msg j).Adds x ∧ ¬ (N.msg j).Rotates x)
    (key : (N.materialize s).key x = some p) : (N.materialize v).key x = some p := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases same : s = v
    · exact same ▸ key
    have hs : s.Nonempty := (sdiff_nonempty.mpr
      (show ¬ s ⊆ v from fun le ↦ same (Subset.antisymm le bar.sub))).mono sdiff_subset
    have lt := N.dag.prior_lt hs
    have prev := ih _ lt (lt.1.trans sub) (bar.restrict (bar.le_prior same) lt.1)
      (fun j hj ↦ old j (sdiff_subset_sdiff_left v lt.1 hj))
    have stop (j) (hj : j ∈ N.dag.batch s) (new : (N.msg j).fresh = some (x,p)) : False := by
      have yes := old _ (bar.batch_sub same hj)
      exact yes.2 (rotates_of_fresh new yes.1)
    by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
    · obtain ⟨i,hi,he⟩ := event
      have one : (Batch.applyOne (N.materialize (N.dag.prior s)) (N.msg i)).key x = some p := by
        obtain ⟨enabled,send⟩ := honest _ (sub hi)
        rw [he,Network.at_event,send] at key
        rw [he,N.dag.prior_event,send,Action.one_eq enabled]
        exact key
      exact prev ((Batch.one_key one).resolve_right (stop i (by rw [he,N.dag.batch_event]; simp)))
    have fork : N.dag.Fork s := ⟨hs,fun i hi he ↦ event ⟨i,hi,he⟩⟩
    rw [Network.at_fork fork] at key
    rcases Batch.key_origin key with early|⟨_,inList,new⟩
    · exact prev early
    obtain ⟨j,hj,rfl⟩ := N.mem_payload.mp inList
    exact (stop _ hj new).elim

end Proofs.BeeKEM.Security.Proximity
