module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoWithin
public import Proofs.BeeKEM.Security.GeneralAdditions

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

open Finset

omit [DecidableEq U] in
theorem of_follows (old : FollowsRemovals N s) : SeesChanges N s := by
  intro i hi u path ds sent j hj lt _ changed
  rcases old _ hi (by rw [Network.isUpdate,sent]) with ⟨all,_⟩|⟨sees,apart⟩
  · exact all _ hj lt changed.structural
  rcases changed with ⟨y,rem⟩|⟨k,hk,_,ki,y,add,rem⟩
  · exact sees _ hj lt _ rem
  exact (apart _ hj lt _ hk ki y add rem).elim

omit [DecidableEq U] in
theorem of_batches (old : OrderedBatches N s) : SeesChanges N s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro i hi u path ds sent j hj lt fixed changed
    have hs : s.Nonempty := ⟨i,hi⟩
    rcases lt_or_ge i (N.dag.cut s) with early|late
    · have mem : i ∈ N.dag.prior s := mem_filter.mpr ⟨hi,early⟩
      have prev : j ∈ N.dag.prior s := mem_filter.mpr ⟨hj,lt.trans early⟩
      refine ih _ (N.dag.prior_lt hs) old.prior _ mem u path ds sent j prev lt fixed ?_
      rcases changed with del|⟨k,hk,jk,ki,w⟩
      · exact .inl del
      exact .inr ⟨k,mem_filter.mpr ⟨hk,ki.trans early⟩,jk,ki,w⟩
    have mem : i ∈ N.dag.batch s := mem_filter.mpr ⟨hi,late⟩
    rcases lt_or_ge j (N.dag.cut s) with past|now
    · exact N.dag.before_batch (mem_filter.mpr ⟨hj,past⟩) mem
    have prev : j ∈ N.dag.batch s := mem_filter.mpr ⟨hj,now⟩
    have fork : N.dag.Fork s := by
      refine ⟨hs,?_⟩
      intro a _ ha
      rw [ha,N.dag.batch_event,mem_singleton] at mem prev
      exact lt.ne (prev.trans mem.symm)
    refine of_follows (old 0 fork) i mem u path ds sent j prev lt fixed ?_
    rcases changed with del|⟨k,hk,jk,ki,w⟩
    · exact .inl del
    exact .inr ⟨k,mem_filter.mpr ⟨hk,now.trans jk.le⟩,jk,ki,w⟩

end Proofs.BeeKEM.Security.Proximity
