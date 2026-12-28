module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoLocate

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all : View} {b t l r : Tree U P} {u x : U} {d : Nat}
    {m : Patch P} {ds : List P.PK} {M : Finset U}
    {v : Version P} {p : P.PK}

def Shared (M : Finset U) (u x : U) (d : Nat) (t : Tree U P) : Prop :=
  ∃ y, (y = x ∨ y ∈ M) ∧ Together u y d t

theorem Shared.move (h : Shared M u x d b)
    (keep : ∀ y, Together u y d b → Together u y d t) : Shared M u x d t := by
  obtain ⟨y,inM,near⟩ := h
  exact ⟨y,inM,keep y near⟩

theorem Together.shared (h : Together u x d t) : Shared M u x d t := ⟨x,.inl rfl,h⟩

namespace Account

private theorem merge_at {w : List (Version P)} {z : Option (Version P)}
    (hl : Account N all x (sweep M l)) (hr : Account N all x (sweep M r))
    (dst : Indexed N all (Tree.mergeNode l r w ds z))
    (src : ∀ v, z = some v → Located N all x (Shared M u x (d+1) t) v)
    (keep : ∀ a, t.key a ≠ none → (l.node r []).key a ≠ none) :
    Account N all x (sweep M (Tree.mergeNode l r w ds z)) := by
  cases z with
  | none =>
    rw [Tree.mergeNode,sweep]
    split <;> exact blank hl hr
  | some y =>
    obtain ⟨a,b,cert,near⟩ := src y rfl
    apply merge cert dst hl hr
    intro clear hx
    obtain ⟨z,rfl|tag,inTree⟩ := near hx
    · exact Option.ne_none_iff_exists'.mp (keep _ inTree.live.2)
    · have dirty := marked.of_key tag (keep _ inTree.live.2)
      rw [marked,clear] at dirty
      contradiction

theorem splice_located (h : Account N all x (sweep M t))
    (dst : Indexed N all (t.splice u m ds)) (pt : t.Perfect) (uniq : t.Unique)
    (layers : ∀ j < t.depth, ∀ v, m.layers.reverse[j]? = some v → Located N all x (Shared M u x (j+1) t) v) :
    Account N all x (sweep M (t.splice u m ds)) := by
  induction t with
  | node l r w il ir =>
    by_cases left : l.key u = none
    · by_cases right : r.key u = none
      · simpa only [Tree.splice,left,right,↓reduceIte] using h
      rw [Tree.splice,ite_eq_left left,ite_eq_right right] at dst ⊢
      have child := ir h.2.1 dst.merge_children.2 pt.2.1 uniq.2.1
      refine merge_at h.1 (child ?_) dst (layers l.depth (Nat.lt_succ_self _)) ?_
      · intro j lt y atJ
        have le : j < l.depth := by
          exact lt.trans_eq pt.2.2.symm
        exact (layers j (Nat.lt_succ_of_lt le) y atJ).move fun group ↦ group.move fun _ near ↦ near.right left le
      · intro z
        simp only [Tree.key,Ne,Option.or_eq_none_iff,Tree.key_splice_none,imp_self]
    rw [Tree.splice,ite_eq_right left] at dst ⊢
    have child := il h.1 dst.merge_children.1 pt.1 uniq.1
    refine merge_at (child ?_) h.2.1 dst (layers l.depth (Nat.lt_succ_self _)) ?_
    · intro j lt y atJ
      exact (layers j (Nat.lt_succ_of_lt lt) y atJ).move fun group ↦ group.move fun _ near ↦ near.left uniq left lt
    · intro z
      simp only [Tree.key,Ne,Option.or_eq_none_iff,Tree.key_splice_none,imp_self]
  | leaf => rw [Tree.splice]; split <;> trivial
  | _ => trivial

theorem splice_shared (h : Account N all x (sweep M t))
    (src : Account N all x (b.install u m)) (dst : Indexed N all (t.splice u m ds))
    (pf : b.Perfect) (pt : t.Perfect) (uniq : t.Unique) (mem : b.Member u)
    (len : m.layers.length = b.depth)
    (carry : ∀ d, Together u x d b → Shared M u x d t) :
    Account N all x (sweep M (t.splice u m ds)) :=
  h.splice_located dst pt uniq fun _ _ _ eq ↦ (locate src pf mem len eq).move (carry _)

end Account

end Proofs.BeeKEM.Security
