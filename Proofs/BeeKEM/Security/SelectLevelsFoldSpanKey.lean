module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartTransfer

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {via goal : P.PK}
variable {K : Keys P} {ops : Nat → Action U P} {v : View} {i j k : Nat}
    {xs ys : List Nat} {q : P.PK}

open Finset

def SeesVia (N : Network U P) (all : View) (x : U) (p via goal : P.PK) (s : View) : Prop :=
  ∀ i ∈ s, ∀ u m ds, N.msg i = .update u m ds → u ≠ x →
    (N.materialize (N.dag.past i)).key x = some p →
    (∃ z ∈ m.layers, Route (broadcasts N all) via z.pk ∧ Route (broadcasts N all) z.pk goal) →
    ∀ j ∈ s, j < i → Fixed u (N.msg j) → Changed N s i j → Affects N x i j →
      j ∈ N.dag.past i

theorem SeesFor.seesVia (ok : SeesFor N x s) (p : P.PK) : SeesVia N all x p via goal s :=
  fun i hi u m ds sent other leaf _ ↦ ok i hi u m ds sent other ⟨p,leaf⟩

theorem transfer_key (honest : N.Honest K ops all) (bound : v ⊆ all) (use : Patch P → Prop)
    (vis :
  ∀ i ∈ v, ∀ u m ds, N.msg i = .update u m ds → u ≠ x →
    (N.materialize (N.dag.past i)).key x = some p →
    use m →
    ∀ j ∈ v, j < i → Fixed u (N.msg j) → Changed N v i j → Affects N x i j →
      j ∈ N.dag.past i) :
  ∀ s ⊆ v, N.dag.Closed s → N.dag.Fork s →
    ∀ xs i ys, (N.dag.batch s).sort = xs ++ i :: ys →
    ∀ u m ds, N.msg i = .update u m ds →
    u ∉ addedUsers (N.payload s) →
    let t := Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)
    t.key u ≠ none → (N.materialize (N.dag.atEvent i)).key x = some p →
    use m →
    ∀ d, Together u x d (N.materialize (N.dag.past i)) →
      Shared (addedUsers (N.payload s)) u x d t := by
  exact transfer_loss honest bound use (fun i hi _ ↦ vis i hi)

theorem SeesVia.carries (vis : SeesVia N all x p via goal v) (honest : N.Honest K ops all)
    (bound : v ⊆ all) : CarriesVia N all x p via goal v :=
  transfer_key honest bound (fun m ↦ ∃ z ∈ m.layers,
    Route (broadcasts N all) via z.pk ∧ Route (broadcasts N all) z.pk goal) vis

theorem CarriesVia.current (vis : CarriesVia N all x p via goal (N.dag.atEvent i))
    (honest : N.Honest K ops all) (sep : SeparatedKeys N ops all) (causal : CausalKeys N all)
    (closed : N.dag.Closed all) {τ : Tape P} (hi : i ∈ all) (sent : ops i = .update u τ)
    (target : goal = τ.key (N.materialize (N.dag.past i)).depth)
    (start : Begins N all x p via) (own : HasPersonal N all x p)
    (route : Route (broadcasts N all) via goal) :
    (N.materialize (N.dag.atEvent i)).key x = some p := by
  subst goal
  have bound := N.dag.event_subset closed hi
  have h := through honest sep causal start bound (N.dag.event_closed _) vis
  have root := (head_layer hi honest sent).2
  have space := materialize_space N (N.dag.atEvent i)
  generalize N.materialize (N.dag.atEvent i) = tree at h root space ⊢
  cases tree with
  | node l r w =>
    match w with
    | [v] =>
      have same := Option.some.inj root
      rw [← same] at route
      exact h.2.2 v rfl own route (by rw [same])
    | [] | _ :: _ :: _ => contradiction
  | _ => contradiction

theorem SeesVia.current (vis : SeesVia N all x p via goal (N.dag.atEvent i))
    (honest : N.Honest K ops all) (sep : SeparatedKeys N ops all) (causal : CausalKeys N all)
    (closed : N.dag.Closed all) {τ : Tape P} (hi : i ∈ all) (sent : ops i = .update u τ)
    (target : goal = τ.key (N.materialize (N.dag.past i)).depth)
    (start : Begins N all x p via) (own : HasPersonal N all x p)
    (route : Route (broadcasts N all) via goal) :
    (N.materialize (N.dag.atEvent i)).key x = some p :=
  (vis.carries honest (N.dag.event_subset closed hi)).current honest sep causal closed hi sent
    target start own route

end Proofs.BeeKEM.Security.Proximity
