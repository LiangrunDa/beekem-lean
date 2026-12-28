module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanSplice

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {via goal : P.PK}
variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

variable (honest : N.Honest K ops all) (sep : SeparatedKeys N ops all)
    (causal : CausalKeys N all) (start : Begins N all x p via)
    (sub : s ⊆ all) (closed : N.dag.Closed s)

def CarriesVia (N : Network U P) (all : View) (x : U) (p via goal : P.PK) (v : View) : Prop :=
  ∀ s ⊆ v, N.dag.Closed s → N.dag.Fork s →
    ∀ xs i ys, (N.dag.batch s).sort = xs ++ i :: ys →
    ∀ u m ds, N.msg i = .update u m ds →
    u ∉ addedUsers (N.payload s) →
    let t := Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)
    t.key u ≠ none → (N.materialize (N.dag.atEvent i)).key x = some p →
    (∃ z ∈ m.layers, Route (broadcasts N all) via z.pk ∧ Route (broadcasts N all) z.pk goal) →
    ∀ d, Together u x d (N.materialize (N.dag.past i)) →
      Shared (addedUsers (N.payload s)) u x d t

theorem CarriesVia.subset (h : CarriesVia N all x p via goal v) (le : s ⊆ v) : CarriesVia N all x p via goal s :=
  fun a ha ↦ h a (ha.trans le)

variable (carry : CarriesVia N all x p via goal s) (fork : N.dag.Fork s)
    (source : ∀ i ∈ N.dag.batch s, Through N all x p via goal (N.materialize (N.dag.past i)))

include honest sep causal start sub closed carry fork source

private theorem through_step (eq : (N.dag.batch s).sort = xs ++ i :: ys) :
    let t := Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)
    let M := addedUsers (N.payload s)
    Through N all x p via goal (sweep M t) → Through N all x p via goal (sweep M (Batch.applyOne t (N.msg i))) := by
  intro t M h
  obtain ⟨hi,_,before⟩ := sorted_prefix eq
  have mem := N.dag.batch_sub s hi
  have hall := sub mem
  have past := (closed i mem).trans sub
  cases he : N.msg i with
  | add =>
    rw [Batch.applyOne]
    split
    · rw [sweep.add]
      exact h.add _ _
    · exact h
  | remove => rw [Batch.applyOne,sweep.remove]; exact h.remove _
  | update u m ds =>
    rw [Batch.applyOne]
    by_cases marked : u ∈ M
    · rw [sweep.splice_marked marked]
      exact h.splice_empty _ _ _
    by_cases miss : t.key u = none
    · rw [splice_of_absent miss]
      exact h
    have idx : Indexed N all t := by
      apply (materialize_indexed honest ((N.dag.prior_lt fork.1).1.trans sub)).pass
      intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact ⟨j,sub (N.dag.batch_sub s ((before j).mp hj).1),rfl⟩
    have sender := (source i hi).next honest sep hall past start
    rw [Network.at_event,he,Message.apply] at sender
    have dst := idx.one hall
    rw [he,Batch.applyOne] at dst
    obtain ⟨member,len⟩ := update_shape honest hall he
    refine h.splice sender dst (materialize_fits _ _).perfect (materialize_indexed honest past).unique
      ((materialize_fits _ _).pass _).perfect idx.unique member len ?_ ?_
    · intro leaf last
      refine carry s (Finset.Subset.refl _) closed fork xs i ys eq u m ds he marked miss ?_ last
      rw [Network.at_event,he,Message.apply]
      exact leaf
    · intro leaf old z hz q dstKey path
      apply causal.agree honest sub closed eq old (z := z) ?_ path
      · rw [Network.at_event,he,Message.apply]
        exact leaf
      · rw [he,Batch.applyOne]
        exact dstKey
      · rw [he,Message.versions]
        exact hz

theorem through_fork (prev : Through N all x p via goal (N.materialize (N.dag.prior s))) :
    Through N all x p via goal (N.materialize s) := by
  let t := N.materialize (N.dag.prior s)
  let M := addedUsers (N.payload s)
  have pass (xs ys : List Nat) (eq : (N.dag.batch s).sort = xs ++ ys)
      (ok : Through N all x p via goal (sweep M (Batch.pass t (xs.map N.msg)))) :
      Through N all x p via goal (sweep M (Batch.pass t (N.payload s))) := by
    induction ys generalizing xs with
    | nil => simpa only [Network.payload,eq,List.append_nil] using ok
    | cons i ys ih =>
      apply ih (xs ++ [i]) (by simpa only [List.append_assoc,List.singleton_append] using eq)
      simpa only [List.map_append,List.map_singleton,Batch.pass,List.foldl_append,
        List.foldl_cons,List.foldl_nil] using through_step honest sep causal start sub closed carry fork source eq ok
  have idx : Indexed N all (Batch.pass t (N.payload s)) := by
    apply (materialize_indexed honest ((N.dag.prior_lt fork.1).1.trans sub)).pass
    intro z hz
    obtain ⟨i,hi,rfl⟩ := N.mem_payload.mp hz
    exact ⟨i,sub (N.dag.batch_sub _ hi),rfl⟩
  rw [Network.at_fork fork,sweep.merge idx.unique]
  exact ((pass [] _ rfl (prev.swept _)).reblank _).finish

omit fork source in
theorem through : Through N all x p via goal (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := N.dag.prior_lt hs
      have prev := ih _ lt (lt.1.trans sub) (N.dag.prior_closed closed) (carry.subset lt.1)
      by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
      · obtain ⟨i,hi,eq⟩ := event
        rw [eq,N.dag.prior_event] at prev
        rw [eq]
        exact prev.next honest sep (sub hi) ((closed i hi).trans sub) start
      refine through_fork honest sep causal start sub closed carry
        ⟨hs,fun i hi he ↦ event ⟨i,hi,he⟩⟩ ?_ prev
      intro i hi
      have past := N.dag.past_lt closed (N.dag.batch_sub s hi)
      exact ih _ past (past.1.trans sub) (N.dag.past_closed _) (carry.subset past.1)
    rw [Finset.not_nonempty_iff_eq_empty.mp hs,Network.start]
    exact Through.blank (by trivial) (by trivial)

end Proofs.BeeKEM.Security.Proximity
