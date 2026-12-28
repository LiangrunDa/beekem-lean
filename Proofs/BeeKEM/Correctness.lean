module

public import Proofs.BeeKEM.Concurrency

@[expose] public section

namespace Proofs.BeeKEM

variable {U : Type} [DecidableEq U] {P : Suite} {K : Keys P}

namespace Network

def Delivery (N : Network U P) (K : Keys P) (s : View) (i : Nat) (x : U) (root : P.PK) :
    Prop :=
  (N.historical s i).root = some root ∧
  N.recover s i x (N.wallet K s x .all) = some (K.sk root) ∧
  ∀ k n : Nat, N.Bound (N.dag.atEvent i) x n →
    ((N.issued s x).filter (n < ·)).card < k →
    N.recover s i x (N.wallet K s x (.last k)) = some (K.sk root)

structure Correct (N : Network U P) (K : Keys P) (ops : Nat → Action U P) (s : View) : Prop where
  state : (N.materialize s).WellFormed K
  agree : ∀ xs : List Nat, xs.toFinset = s → N.receive xs = N.materialize s
  merge : N.dag.Fork s → (N.materialize s).secret K = none ∧
    ∀ x, (N.materialize s).Member x ↔
      ((N.materialize (N.dag.prior s)).Member x ∨ ∃ j ∈ N.dag.batch s, (N.msg j).Adds x) ∧
      ¬ ∃ j ∈ N.dag.batch s, (N.msg j).Removes x
  event : ∀ i ∈ s, let t := N.materialize (N.dag.past i)
                   N.historical s i = (ops i).next K t ∧
                   (N.historical s i).secret K = (ops i).output K t ∧
                   ∀ x, (N.historical s i).Member x ↔
                     (t.Member x ∨ (ops i).Adds x) ∧ ¬ (ops i).Removes x
  process : ∀ i ∈ s, ∀ x p, (N.materialize (N.dag.past i)).key x = some p →
    x ≠ (ops i).author →
    let t := N.materialize (N.dag.past i)
    processMessage t (N.msg i) x (K.sk p) = ((ops i).next K t, (ops i).output K t)
  updates : ∀ i ∈ s, ∀ u τ, ops i = .update u τ →
    ∀ x, (N.materialize (N.dag.past i)).Member x →
      N.Delivery K s i x (τ.key (N.materialize (N.dag.past i)).depth)

variable {N : Network U P} {ops : Nat → Action U P} {s : View}

theorem correctness (hc : N.dag.Closed s) (hh : N.Honest K ops s) (ho : N.Ok K ops s) :
    N.Correct K ops s where
  state := wellFormed hc hh ho
  agree xs h := by rw [receive, h]
  merge hf := ⟨no_secret K hf, fork_membership hf⟩
  event i hi := by
    have ha := (hh i hi).1
    dsimp only
    rw [historical_next hc hh hi]
    exact ⟨rfl, Action.secret_next ha, Action.membership ha⟩
  process i hi x p hx hne := by
    rw [(hh i hi).2]
    exact Action.process_correct (past_wf hc hh ho hi) (hh i hi).1 (ho i hi) hx hne
  updates i hi u τ hu x hx :=
    ⟨(historical_update hc hh ho hi hu).1, cuc hc hh ho hi hu hx,
      fun _ _ hb recent ↦ window_cuc hc hh ho hi hu hx hb recent⟩

def trials (N : Network U P) (K : Keys P) (ops : Nat → Action U P) (s : View) : List (Trial P) :=
  s.sort.flatMap fun i ↦ (ops i).checks K (N.materialize (N.dag.past i))

theorem ok_iff : N.Ok K ops s ↔ ∀ e ∈ N.trials K ops s, e.ok := by
  constructor
  · intro h e he
    obtain ⟨i, hi, he'⟩ := List.mem_flatMap.mp he
    exact h _ ((Finset.mem_sort _).mp hi) e he'
  · intro h i hi e he
    exact h e (List.mem_flatMap.mpr ⟨i, (Finset.mem_sort _).mpr hi, he⟩)

end Network
end Proofs.BeeKEM
