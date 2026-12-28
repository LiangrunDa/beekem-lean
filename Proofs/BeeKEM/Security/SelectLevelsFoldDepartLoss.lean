module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartPrefix

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

variable {j a c e f k : Nat} {M : Finset U} {keep : Nat → Bool} {S : Finset U}

open Finset

def Loss (N : Network U P) (v : View) (i : Nat) : Prop :=
  ∃ s ⊆ v, N.dag.Closed s ∧ i ∈ N.dag.batch s ∧
    ∃ a ∈ N.dag.batch s, a < i ∧ a ∉ N.dag.past i ∧
      ((∃ y, (N.msg a).Removes y) ∨
        ∃ y, (N.msg a).Adds y ∧
          (∃ c ∈ N.dag.batch s, a < c ∧ c < i ∧ (N.msg c).Removes y) ∧
          ∀ e ∈ N.dag.batch s, e < a → (N.msg e).Adds y →
            ¬ (∀ k ∈ N.dag.batch s, e < k → k < a → ¬ (N.msg k).Removes y))

theorem loss_add (sub : s ⊆ v) (closed : N.dag.Closed s)
    (eq : (N.dag.batch s).sort = xs ++ i :: ys)
    (ha : a ∈ xs) (no : a ∉ N.dag.past i)
    (fresh : ¬ Duplicate N (N.materialize (N.dag.prior s)) xs a)
    (add : (N.msg a).Adds y) (hc : c ∈ xs) (lt : a < c) (rem : (N.msg c).Removes y) :
    Loss N v i := by
  obtain ⟨hi,_,earlier⟩ := sorted_prefix eq
  obtain ⟨ba,ai⟩ := (earlier a).mp ha
  obtain ⟨bc,ci⟩ := (earlier c).mp hc
  refine ⟨s,sub,closed,hi,a,ba,ai,no,.inr ⟨y,add,⟨_,bc,lt,ci,rem⟩,?_⟩⟩
  intro e he ea first stays
  exact fresh ⟨y,add,.inr ⟨e,(earlier e).mpr ⟨he,ea.trans ai⟩,ea,first,
    fun k hk ↦ stays _ ((earlier k).mp hk).1⟩⟩

end Proofs.BeeKEM.Security.Proximity
