module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartExposed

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

def PriorInvite (N : Network U P) (ops : Nat → Action U P) (s : View) (c : Nat) (u : U) : Prop :=
  ∃ a ∈ s, a < c ∧ (ops a).author = u ∧ TogetherIn N.dag s a c ∧
    ∃ y, (N.msg a).Adds y ∧ (N.msg c).Removes y ∧
      ∀ k ∈ s, a < k → k < c → ¬ (N.msg k).Removes y

noncomputable def pairs (N : Network U P) (ops : Nat → Action U P)
    (S : Finset U) (s : View) : Finset (Nat × U) := by
  classical
  exact (removed N s ×ˢ S).filter fun z ↦ PriorInvite N ops s z.1 z.2

omit [DecidableEq U] in
theorem mem_pairs : (c,u) ∈ pairs N ops S s ↔
    c ∈ removed N s ∧ u ∈ S ∧ PriorInvite N ops s c u := by
  classical
  simp only [pairs,mem_filter,mem_product,and_assoc]

omit [DecidableEq U] in
theorem bound : (pairs N ops S s).card ≤ (removed N s).card * S.card := by
  classical
  rw [pairs,← card_product]
  exact card_filter_le ..

omit [DecidableEq U] in
theorem pairs_mono (sub : s ⊆ v) (ok : Covered N s v) (same : removed N s = removed N v) :
    pairs N ops S s ⊆ pairs N ops S v := by
  rintro ⟨c,u⟩ h
  obtain ⟨hc,hu,a,ha,ac,auth,co,y,add,del,clear⟩ := mem_pairs.mp h
  refine mem_pairs.mpr ⟨removed_mono sub hc,hu,a,sub ha,ac,auth,co.mono sub,y,add,del,?_⟩
  intro k hk ak kc rem
  exact clear k (retained ok same (mem_removed.mp hc).1 hk kc rem) ak kc rem

omit [DecidableEq U] in

theorem earliest (ha : a ∈ N.dag.batch s) (hc : c ∈ N.dag.batch s)
    (ac : a < c) (del : (N.msg c).Removes y) :
    ∃ k ∈ N.dag.batch s, a < k ∧ k ≤ c ∧ (N.msg k).Removes y ∧
      ∀ e ∈ s, a < e → e < k → ¬ (N.msg e).Removes y := by
  classical
  let later := s.filter fun e ↦ a < e ∧ (N.msg e).Removes y
  have present : c ∈ later := mem_filter.mpr ⟨N.dag.batch_sub _ hc,ac,del⟩
  have nonempty : later.Nonempty := ⟨c,present⟩
  have first := later.min'_mem nonempty
  obtain ⟨mem,lt,rem⟩ := mem_filter.mp first
  exact ⟨_,mem_filter.mpr ⟨mem,(mem_filter.mp ha).2.trans lt.le⟩,lt,later.min'_le c present,rem,
    fun e he ae ek gone ↦ ek.not_ge (later.min'_le e (mem_filter.mpr ⟨he,ae,gone⟩))⟩

end Departures

end Proofs.BeeKEM.Security.Proximity
