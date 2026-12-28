module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampCompare

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View} {i j k : Nat}
    {xs ys : List Nat} {q : P.PK}

open Finset

def CausalKeys (N : Network U P) (all : View) : Prop :=
  ∀ i ∈ all, ∀ z ∈ (N.msg i).versions, ∀ j ∈ all, ∀ x q,
    (N.msg j).Rotates x → (N.msg j).fresh = some (x,q) →
    Route (broadcasts N all) q z.pk → j ∈ N.dag.atEvent i

theorem CausalKeys.agree (causal : CausalKeys N all)
    (honest : N.Honest K ops all) (sub : s ⊆ all) (closed : N.dag.Closed s)
    (eq : (N.dag.batch s).sort = xs ++ i :: ys)
    (old : x ∉ addedUsers (N.payload s)) {z : Version P}
    (version : z ∈ (N.msg i).versions) (path : Route (broadcasts N all) q z.pk)
    (src : (N.materialize (N.dag.atEvent i)).key x = some p)
    (dst : (Batch.applyOne (Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg))
      (N.msg i)).key x = some q) : p = q := by
  obtain ⟨hi,_,before⟩ := sorted_prefix eq
  have mem := N.dag.batch_sub s hi
  have sub_event := N.dag.event_subset closed mem
  have both : N.dag.prior s ⊆ N.dag.atEvent i :=
    fun _ hj ↦ mem_insert_of_mem (N.dag.before_batch hj hi)
  have bar := (Barrier.split_of_nonempty N.dag (show s.Nonempty from ⟨i,mem⟩)).restrict both sub_event
  have order : (xs ++ [i]).SortedLT := by
    have whole := (N.dag.batch s).sortedLT_sort.pairwise
    rw [eq,← List.singleton_append,← List.append_assoc,List.pairwise_append] at whole
    exact List.sortedLT_iff_pairwise.mpr whole.1
  have part (j) (hj : j ∈ xs ++ [i]) : j ∈ N.dag.batch s := by
    rcases List.mem_append.mp hj with ha|ha
    · exact ((before _).mp ha).1
    obtain rfl := List.mem_singleton.mp ha
    exact hi
  refine key_compare honest (sub_event.trans sub) (N.dag.event_closed _) bar order ?_
    (fun _ ha j hj ↦ N.dag.ranked (N.dag.before_batch ha (part j hj))) ?_ ?_ src ?_
  · intro j hj
    obtain ⟨hit,no⟩ := mem_sdiff.mp hj
    rcases mem_insert.mp hit with rfl|earlier
    · exact List.mem_append_right _ List.mem_cons_self
    apply List.mem_append_left
    apply (before _).mpr
    exact ⟨by rw [← prior_diff_batch]; exact mem_sdiff.mpr ⟨sub_event hit,no⟩,N.dag.ranked earlier⟩
  · intro j hj add
    exact old (mem_addedUsers.mpr ⟨_,N.mem_payload.mpr ⟨j,part _ hj,rfl⟩,add⟩)
  · intro j hj rot fresh
    exact causal _ (sub mem) z version j (sub (N.dag.batch_sub s (part j hj))) x q rot fresh path
  · simpa only [List.map_append,List.map_singleton,Batch.pass,List.foldl_append,
      List.foldl_cons,List.foldl_nil] using dst

end Proofs.BeeKEM.Security.Proximity
