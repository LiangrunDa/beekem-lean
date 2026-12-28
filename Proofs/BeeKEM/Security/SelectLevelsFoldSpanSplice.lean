module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanMerge

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all : View} {b t l r : Tree U P} {u x : U} {d : Nat}
    {m : Patch P} {ds : List P.PK} {M : Finset U}
    {v : Version P} {p : P.PK}

namespace Through

variable {via goal : P.PK}

theorem splice_located (h : Through N all x p via goal (sweep M t))
    (dst : Indexed N all (t.splice u m ds)) (pt : t.Perfect) (uniq : t.Unique)
    (layers : ∀ j < t.depth, ∀ v, m.layers.reverse[j]? = some v →
      Supports N all x p via goal M (t.splice u m ds) (Shared M u x (j+1) t) v) :
    Through N all x p via goal (sweep M (t.splice u m ds)) := by
  induction t with
  | node l r w il ir =>
    by_cases left : l.key u = none
    · by_cases right : r.key u = none
      · simpa only [Tree.splice,left,right,↓reduceIte] using h
      rw [Tree.splice,ite_eq_left left,ite_eq_right right] at dst layers ⊢
      have child := ir h.2.1 dst.merge_children.2 pt.2.1 uniq.2.1
      refine merge_at h.1 (child ?_) dst (layers l.depth (Nat.lt_succ_self _)) ?_
      · intro j lt y atJ
        have le : j < l.depth := by
          exact lt.trans_eq pt.2.2.symm
        refine (layers j (Nat.lt_succ_of_lt le) y atJ).move
          (fun group ↦ group.move fun _ near ↦ near.right left le) ?_
        intro q leaf
        have live : r.key x ≠ none :=
          mt (Tree.key_splice_none r u x m ds).mpr (by simp [leaf])
        have absent := (uniq.2.2 x).resolve_right live
        rw [Tree.key_mergeNode,absent,Option.none_or]
        exact leaf
      · intro z
        simp only [Tree.key,Ne,Option.or_eq_none_iff,Tree.key_splice_none,imp_self]
    rw [Tree.splice,ite_eq_right left] at dst layers ⊢
    have child := il h.1 dst.merge_children.1 pt.1 uniq.1
    refine merge_at (child ?_) h.2.1 dst (layers l.depth (Nat.lt_succ_self _)) ?_
    · intro j lt y atJ
      refine (layers j (Nat.lt_succ_of_lt lt) y atJ).move
        (fun group ↦ group.move fun _ near ↦ near.left uniq left lt) ?_
      intro q leaf
      rw [Tree.key_mergeNode,leaf]
      rfl
    · intro z
      simp only [Tree.key,Ne,Option.or_eq_none_iff,Tree.key_splice_none,imp_self]
  | leaf => rw [Tree.splice]; split <;> trivial
  | _ => trivial

theorem splice (h : Through N all x p via goal (sweep M t))
    (src : Through N all x p via goal (b.install u m)) (dst : Indexed N all (t.splice u m ds))
    (pf : b.Perfect) (unique : b.Unique) (pt : t.Perfect) (uniq : t.Unique)
    (mem : b.Member u) (len : m.layers.length = b.depth)
    (carry : (b.install u m).key x = some p →
      (∃ z ∈ m.layers, Route (broadcasts N all) via z.pk ∧ Route (broadcasts N all) z.pk goal) → ∀ d, Together u x d b → Shared M u x d t)
    (agree : (b.install u m).key x = some p → x ∉ M → ∀ v ∈ m.layers, ∀ q,
      (t.splice u m ds).key x = some q → Route (broadcasts N all) q v.pk → p = q) :
    Through N all x p via goal (sweep M (t.splice u m ds)) := by
  apply h.splice_located dst pt uniq
  intro j _ v atJ own path last
  obtain ⟨near,leaf⟩ := locate src pf unique mem len atJ own path last
  have hz : v ∈ m.layers := List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨j,atJ⟩)
  exact ⟨carry leaf ⟨v,hz,path,last⟩ _ near,fun old ↦ agree leaf old v hz⟩

end Through

end Proofs.BeeKEM.Security
