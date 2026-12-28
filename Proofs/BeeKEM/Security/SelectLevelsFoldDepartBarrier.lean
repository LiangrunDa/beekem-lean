module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartTransfer

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

variable {j a c e f k : Nat} {M : Finset U} {keep : Nat → Bool} {S : Finset U}

open Finset
open scoped Finset

namespace Departures

def TogetherIn (g : DAG) (v : View) (a c : Nat) : Prop :=
  ∃ s ⊆ v, a ∈ g.batch s ∧ c ∈ g.batch s

variable {g : DAG} {z : View}

theorem TogetherIn.mono (pair : TogetherIn g s a c) (sub : s ⊆ v) : TogetherIn g v a c := by
  obtain ⟨b,le,ha,hc⟩ := pair
  exact ⟨b,le.trans sub,ha,hc⟩

theorem TogetherIn.same_batch (pair : TogetherIn g s a c) (hc : c ∈ g.batch s) :
    a ∈ g.batch s := by
  obtain ⟨b,le,ha,mem⟩ := pair
  rw [← prior_diff_batch] at hc ⊢
  have bar : Barrier g (b ∩ g.prior s) b := by
    refine ⟨inter_subset_left,?_⟩
    intro i hi no j hj
    have late : i ∉ g.prior s := fun p ↦ no (mem_inter.mpr ⟨hi,p⟩)
    exact g.before_batch (mem_inter.mp hj).2
      (show i ∈ g.batch s by rw [← prior_diff_batch]; exact mem_sdiff.mpr ⟨le hi,late⟩)
  have ne : b ≠ b ∩ g.prior s := by
    intro eq
    have inside := g.batch_sub _ mem
    exact (mem_sdiff.mp hc).2 (mem_inter.mp (eq ▸ inside)).2
  have out := mem_sdiff.mp (bar.batch_sub ne ha)
  exact mem_sdiff.mpr ⟨le out.1,fun old ↦ out.2 (mem_inter.mpr ⟨out.1,old⟩)⟩

omit [DecidableEq U] in
theorem same_target {z : Message U P} (a : z.Removes x) (b : z.Removes y) : x = y := by
  cases z <;> simp [Message.Removes] at a b
  exact a.trans b.symm

end Departures

end Proofs.BeeKEM.Security.Proximity
