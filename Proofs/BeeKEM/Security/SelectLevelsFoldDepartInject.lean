module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartBetween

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

def Projects (N : Network U P) (s : View) (z w : Nat × U) : Prop :=
  z.2 = w.2 ∧ w.1 ≤ z.1 ∧ ∃ y, (N.msg w.1).Removes y ∧ (N.msg z.1).Removes y ∧
    ∀ k ∈ s, w.1 ≤ k → k < z.1 → ¬ (N.msg k).Removes y

omit [DecidableEq U] in
theorem project (sub : s ⊆ v) (ok : Covered N s v) (z : Nat × U) :
    ∃ w, z ∈ pairs N ops S s → w ∈ pairs N ops S v ∧ Projects N s z w := by
  rcases z with ⟨c,u⟩
  by_cases h : (c,u) ∈ pairs N ops S s
  · obtain ⟨hc,hu,a,ha,ac,auth,co,y,add,del,clear⟩ := mem_pairs.mp h
    obtain ⟨l,hl,al,lc,gone,free⟩ := earlier sub (mem_removed.mp hc).1 ac del
    have marked : l ∈ removed N v := by
      rcases lc.eq_or_lt with eq|lt
      · exact eq.symm ▸ removed_mono sub hc
      exact (ok c (mem_removed.mp hc).1 l hl lt ⟨y,gone⟩).resolve_left
        (fun here ↦ clear l here al lt gone)
    exact ⟨(l,u),fun _ ↦ ⟨mem_pairs.mpr ⟨marked,hu,a,sub ha,al,auth,
      (co.mono sub).between hl al lc,y,add,gone,free⟩,rfl,lc,y,gone,del,
      fun k hk lk ↦ clear _ hk (al.trans_le lk)⟩⟩
  exact ⟨(c,u),fun hp ↦ (h hp).elim⟩

omit [DecidableEq U] in
theorem Projects.unique {z z' w : Nat × U} (h : Projects N s z w) (h' : Projects N s z' w)
    (hz : z.1 ∈ s) (hz' : z'.1 ∈ s) : z = z' := by
  obtain ⟨who,le,y,first,last,free⟩ := h
  obtain ⟨who',le',y',first',last',free'⟩ := h'
  obtain rfl := same_target first first'
  exact Prod.ext (le_antisymm (le_of_not_gt fun lt ↦ free _ hz' le' lt last')
    (le_of_not_gt fun lt ↦ free' _ hz le lt last)) (who.trans who'.symm)

omit [DecidableEq U] in
theorem pairs_card_mono (sub : s ⊆ v) (ok : Covered N s v) :
    (pairs N ops S s).card ≤ (pairs N ops S v).card := by
  choose f hf using project (N := N) (ops := ops) (S := S) sub ok
  apply card_le_card_of_injOn f (fun z hz ↦ (hf z hz).1)
  intro z hz z' hz' eq
  have mem : ∀ z ∈ pairs N ops S s, z.1 ∈ s := by
    rintro ⟨_,_⟩ hit
    exact (mem_removed.mp (mem_pairs.mp hit).1).1
  exact (hf z hz).2.unique (eq.symm ▸ (hf z' hz').2) (mem _ hz) (mem _ hz')

end Departures

end Proofs.BeeKEM.Security.Proximity
