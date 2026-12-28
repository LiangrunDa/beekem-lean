module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampCarry
public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {goal : P.PK}
variable {K : Keys P} {ops : Nat → Action U P} {v : View} {i j k : Nat}
    {xs ys : List Nat} {q : P.PK}

open Finset

def SeesKey (N : Network U P) (all : View) (x : U) (p goal : P.PK) (s : View) : Prop :=
  ∀ i ∈ s, ∀ u m ds, N.msg i = .update u m ds → u ≠ x →
    (N.materialize (N.dag.past i)).key x = some p →
    (∃ z ∈ m.layers, Route (broadcasts N all) z.pk goal) →
    ∀ j ∈ s, j < i → Fixed u (N.msg j) → Changed N s i j → Affects N x i j →
      j ∈ N.dag.past i

theorem SeesFor.seesKey (ok : SeesFor N x s) (p : P.PK) : SeesKey N all x p goal s :=
  fun i hi u m ds sent other leaf _ ↦ ok i hi u m ds sent other ⟨p,leaf⟩

theorem SeesKey.carries (vis : SeesKey N all x p goal v) (honest : N.Honest K ops all)
    (bound : v ⊆ all) : CarriesKey N all x p goal v :=
  transfer_key honest bound (fun m ↦ ∃ z ∈ m.layers, Route (broadcasts N all) z.pk goal) vis

theorem SeesKey.via (vis : SeesKey N all x p goal s) (z : P.PK) : SeesVia N all x p z goal s :=
  fun i hi u m ds sent other leaf ⟨v,hv,_,last⟩ ↦ vis i hi u m ds sent other leaf ⟨v,hv,last⟩

theorem SeesKey.current (vis : SeesKey N all x p goal (N.dag.atEvent i))
    (honest : N.Honest K ops all) (sep : SeparatedKeys N ops all) (causal : CausalKeys N all)
    (closed : N.dag.Closed all) {τ : Tape P} (hi : i ∈ all) (sent : ops i = .update u τ)
    (target : goal = τ.key (N.materialize (N.dag.past i)).depth)
    (path : Ancestor N ops all (.person x j) (.layer i 0)) (pk : N.personal x j = some p) :
    (N.materialize (N.dag.atEvent i)).key x = some p := by
  obtain ⟨_,⟨issued,actual⟩,route⟩ := path.to_root closed honest hi sent
  obtain rfl := Option.some.inj (actual.symm.trans pk)
  have own : HasPersonal N all x _ := ⟨j,issued,actual⟩
  subst goal
  exact (vis.via _).current honest sep causal closed hi sent rfl (.personal sep own) own route

end Proofs.BeeKEM.Security.Proximity
