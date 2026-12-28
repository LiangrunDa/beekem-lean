module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampSplice
public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanCarry

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {goal : P.PK}
variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

variable (honest : N.Honest K ops all) (sep : SeparatedKeys N ops all)
    (causal : CausalKeys N all)
    (sub : s ⊆ all) (closed : N.dag.Closed s)

def CarriesKey (N : Network U P) (all : View) (x : U) (p goal : P.PK) (v : View) : Prop :=
  ∀ s ⊆ v, N.dag.Closed s → N.dag.Fork s →
    ∀ xs i ys, (N.dag.batch s).sort = xs ++ i :: ys →
    ∀ u m ds, N.msg i = .update u m ds →
    u ∉ addedUsers (N.payload s) →
    let t := Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)
    t.key u ≠ none → (N.materialize (N.dag.atEvent i)).key x = some p →
    (∃ z ∈ m.layers, Route (broadcasts N all) z.pk goal) →
    ∀ d, Together u x d (N.materialize (N.dag.past i)) →
      Shared (addedUsers (N.payload s)) u x d t

theorem CarriesKey.subset (h : CarriesKey N all x p goal v) (le : s ⊆ v) : CarriesKey N all x p goal s :=
  fun a ha ↦ h a (ha.trans le)

theorem CarriesKey.via_self (h : CarriesKey N all x p goal s) :
    CarriesVia N all x p p goal s := by
  rintro v le cl fork xs j ys eq u path ds up old t live leaf ⟨z,hz,_,last⟩
  exact h v le cl fork xs j ys eq u path ds up old live leaf ⟨z,hz,last⟩

variable (carry : CarriesKey N all x p goal s) (fork : N.dag.Fork s)
    (source : ∀ i ∈ N.dag.batch s, Track N all x p goal (N.materialize (N.dag.past i)))

include honest sep causal sub closed carry fork source

theorem track_fork (prev : Track N all x p goal (N.materialize (N.dag.prior s))) :
    Track N all x p goal (N.materialize s) := by
  by_cases own : HasPersonal N all x p
  · exact through_fork honest sep causal (.personal sep own) sub closed carry.via_self fork source prev
  exact Track.absent own

omit fork source in
theorem track : Track N all x p goal (N.materialize s) := by
  by_cases own : HasPersonal N all x p
  · exact through honest sep causal (.personal sep own) sub closed carry.via_self
  exact Track.absent own

end Proofs.BeeKEM.Security.Proximity
