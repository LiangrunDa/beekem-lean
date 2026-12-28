module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartInject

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

noncomputable def rank (N : Network U P) (ops : Nat → Action U P)
    (S : Finset U) (v : View) : Nat :=
  (removed N v).card + (pairs N ops S v).card

omit [DecidableEq U] in
theorem rank_mono (sub : s ⊆ v) (ok : Covered N s v) : rank N ops S s ≤ rank N ops S v :=
  Nat.add_le_add (card_le_card (removed_mono sub)) (pairs_card_mono sub ok)

theorem rank_drop (auth : Authored N ops all) (honest : N.Honest K ops all)
    (sub : v ⊆ all) (closed : N.dag.Closed v) (pool : Within N v S)
    (up : N.isUpdate i = true) (loss : Loss N v i) :
    rank N ops S (N.dag.atEvent i) < rank N ops S v := by
  have inc : N.dag.atEvent i ⊆ v := by
    obtain ⟨s,ss,cl,hi,_⟩ := loss
    exact (N.dag.event_subset cl (N.dag.batch_sub s hi)).trans ss
  by_cases same : removed N (N.dag.atEvent i) = removed N v
  · exact Nat.add_lt_add_of_le_of_lt (le_of_eq (congrArg card same))
      (card_lt_card (fewer_pairs auth sub up honest closed pool loss same))
  have strict : removed N (N.dag.atEvent i) ⊂ removed N v :=
    ⟨removed_mono inc,fun le ↦ same (Subset.antisymm (removed_mono inc) le)⟩
  exact Nat.add_lt_add_of_lt_of_le (card_lt_card strict) (pairs_card_mono inc (covered (inc (mem_insert_self ..)) up))

variable (honest : N.Honest K ops all) (sub : v ⊆ all)
include honest sub

theorem remove_target (closed : N.dag.Closed v) (pool : Within N v S)
    (hc : c ∈ v) (del : (N.msg c).Removes y) : y ∈ S := by
  obtain ⟨enabled,send⟩ := honest c (sub hc)
  rw [send] at del
  cases he : ops c <;> simp [he,Action.send,Message.Removes] at del
  rw [he] at enabled
  subst y
  exact (pool.subset (closed c hc)).member honest ((closed c hc).trans sub) enabled.2

theorem other_target (ha : a ∈ v) (add : (N.msg a).Adds y) : (ops a).author ≠ y := by
  obtain ⟨enabled,send⟩ := honest a (sub ha)
  rw [send] at add
  cases he : ops a <;> simp [he,Action.send,Message.Adds] at add
  rw [he] at enabled
  subst y
  simp only [Action.author]
  rintro rfl
  exact Option.ne_none_iff_exists'.mpr enabled.1 enabled.2

theorem rank_bound (closed : N.dag.Closed v) (pool : Within N v S) :
    rank N ops S v ≤ (removed N v).card * S.card := by
  classical
  let whole := removed N v ×ˢ S
  let diag := whole.filter fun z ↦ (N.msg z.1).Removes z.2
  have covers : removed N v ⊆ diag.image Prod.fst := by
    intro c hc
    obtain ⟨mem,y,gone,_⟩ := mem_removed.mp hc
    have known := remove_target honest sub closed pool mem gone
    exact mem_image.mpr ⟨(c,y),mem_filter.mpr ⟨mem_product.mpr ⟨hc,known⟩,gone⟩,rfl⟩
  have apart : Disjoint diag (pairs N ops S v) := by
    rw [disjoint_left]
    rintro ⟨c,u⟩ hd hp
    obtain ⟨_,_,a,ha,_,eq,_,y,add,gone,_⟩ := mem_pairs.mp hp
    exact other_target honest sub ha add (eq.trans (same_target (mem_filter.mp hd).2 gone))
  have both : diag ∪ pairs N ops S v ⊆ whole :=
    union_subset (filter_subset ..) (filter_subset ..)
  rw [rank,← card_product]
  have cost : (removed N v).card ≤ diag.card := (card_le_card covers).trans card_image_le
  refine (Nat.add_le_add cost (le_refl (pairs N ops S v).card)).trans ?_
  rw [← card_union_of_disjoint apart]
  exact card_le_card both

end Departures

end Proofs.BeeKEM.Security.Proximity
