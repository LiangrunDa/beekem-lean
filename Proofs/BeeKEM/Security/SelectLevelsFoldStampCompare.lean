module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampBase

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View} {i j k : Nat}
    {xs ys : List Nat} {q : P.PK}

open Finset

theorem key_compare (honest : N.Honest K ops all) (sub : s ⊆ all) (closed : N.dag.Closed s)
    (bar : Barrier N.dag v s) (order : xs.SortedLT)
    (incl : ∀ j ∈ s \ v, j ∈ xs) (after : ∀ a ∈ v, ∀ j ∈ xs, a < j)
    (old : ∀ j ∈ xs, ¬ (N.msg j).Adds x)
    (prior : ∀ j ∈ xs, (N.msg j).Rotates x → (N.msg j).fresh = some (x,q) → j ∈ s)
    (src : (N.materialize s).key x = some p)
    (dst : (Batch.pass (N.materialize v) (xs.map N.msg)).key x = some q) : p = q := by
  classical
  let turns := xs.toFinset.filter fun j ↦ (N.msg j).Rotates x
  have mem (j) : j ∈ turns ↔ j ∈ xs ∧ (N.msg j).Rotates x := by
    simp only [turns,mem_filter,List.mem_toFinset]
  by_cases any : turns.Nonempty
  · let j := turns.max' any
    obtain ⟨hj,rot⟩ := (mem j).mp (turns.max'_mem any)
    obtain ⟨k,hk,le,new⟩ := Network.pass_since
      (order.pairwise.imp Nat.le_of_lt) hj rot dst
    have ident : k = j :=
      Nat.le_antisymm (turns.le_max' _ ((mem k).mpr ⟨hk,rotates_of_fresh new (old k hk)⟩)) le
    subst k
    have bound : N.Bound s x (j+1) := .inr ⟨j,prior _ hj rot new,rfl,rot⟩
    rcases Network.key_origin closed (fun l hl ↦ honest l (sub hl)) bound src with
      ⟨no,_⟩|⟨l,hl,le,other⟩
    · contradiction
    have inside := incl l (mem_sdiff.mpr ⟨hl,fun hv ↦
      (after l hv j hj).not_ge (Nat.le_of_succ_le_succ le)⟩)
    have ident : l = j := Nat.le_antisymm
      (turns.le_max' _ ((mem l).mpr ⟨inside,rotates_of_fresh other (old l inside)⟩))
      (Nat.le_of_succ_le_succ le)
    subst l
    exact (Prod.mk.inj (Option.some.inj (other.symm.trans new))).2
  · have fixed (j) (hj : j ∈ xs) : ¬ (N.msg j).Adds x ∧ ¬ (N.msg j).Rotates x :=
      ⟨old j hj,fun rot ↦ any ⟨j,(mem j).mpr ⟨hj,rot⟩⟩⟩
    have start := previous_key honest sub bar (fun j hj ↦ fixed j (incl _ hj)) src
    rcases Batch.pass_key dst with from_base|⟨_,inList,new⟩
    · exact Option.some.inj (start.symm.trans from_base)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp inList
    exact ((fixed j hj).2 (rotates_of_fresh new (old _ hj))).elim

end Proofs.BeeKEM.Security.Proximity
