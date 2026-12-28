module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartBarrier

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

def Exposed (N : Network U P) (v : View) (c : Nat) (y : U) : Prop :=
  ∃ i ∈ v, N.isUpdate i = true ∧ c < i ∧
    (c ∉ N.dag.past i ∨ ∃ a ∈ v, a < c ∧ (N.msg a).Adds y ∧ a ∉ N.dag.past i)

noncomputable def removed (N : Network U P) (v : View) : View := by
  classical
  exact v.filter fun c ↦ ∃ y, (N.msg c).Removes y ∧ Exposed N v c y

omit [DecidableEq U] in
theorem mem_removed : c ∈ removed N v ↔ c ∈ v ∧ ∃ y, (N.msg c).Removes y ∧ Exposed N v c y := by
  classical
  rw [removed,mem_filter]

omit [DecidableEq U] in
theorem removed_mono (sub : s ⊆ v) : removed N s ⊆ removed N v := by
  intro c hc
  obtain ⟨mem,y,rem,i,hi,up,lt,gap⟩ := mem_removed.mp hc
  refine mem_removed.mpr ⟨sub mem,y,rem,i,sub hi,up,lt,gap.imp_right ?_⟩
  rintro ⟨a,ha,rest⟩
  exact ⟨a,sub ha,rest⟩

def Covered (N : Network U P) (s v : View) : Prop :=
  ∀ c ∈ s, ∀ k ∈ v, k < c → (∃ y, (N.msg k).Removes y) → k ∈ s ∨ k ∈ removed N v

omit [DecidableEq U] in
theorem covered (hi : i ∈ v) (up : N.isUpdate i = true) : Covered N (N.dag.atEvent i) v := by
  rintro c hc k hk kc ⟨y,rem⟩
  by_cases yes : k ∈ N.dag.past i
  · exact .inl (mem_insert_of_mem yes)
  have le : c ≤ i := (mem_insert.mp hc).elim le_of_eq fun h ↦ (N.dag.ranked h).le
  exact .inr (mem_removed.mpr ⟨hk,y,rem,i,hi,up,kc.trans_le le,.inl yes⟩)

omit [DecidableEq U] in
theorem retained (ok : Covered N s v) (same : removed N s = removed N v)
    (hc : c ∈ s) (hk : k ∈ v) (kc : k < c) (rem : (N.msg k).Removes y) : k ∈ s := by
  rcases ok c hc k hk kc ⟨y,rem⟩ with mem|gone
  · exact mem
  rw [← same] at gone
  exact (mem_removed.mp gone).1

end Departures

end Proofs.BeeKEM.Security.Proximity
