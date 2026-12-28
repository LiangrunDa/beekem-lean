module

public import Proofs.BeeKEM.Security.RootPlacement

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {t l r : Tree U P} {p : P.PK} {w vs : List (Version P)}
  {reg group : P.PK → Prop} {m : Patch P} {u : U} {ds : List P.PK}

theorem mergeNode_sources (l r : Tree U P) (w : List (Version P)) (ds : List P.PK)
    (fresh : Option (Version P)) :
    ∃ z, Tree.mergeNode l r w ds fresh = .node l r z ∧
      ∀ v ∈ z, v ∈ w ∨ fresh = some v := by
  unfold Tree.mergeNode
  split
  · exact ⟨_, rfl, by simp⟩
  · rename_i v
    split
    · split <;> exact ⟨_, rfl, by simp⟩
    · rename_i a tail he
      refine ⟨_, rfl, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact .inr rfl
      · rw [← he] at h
        exact .inl (List.mem_filter.mp h).1

theorem Stored.mergeNode {fresh : Option (Version P)}
    (h : Stored p (Tree.mergeNode l r w ds fresh)) :
    Stored p (.node l r w) ∨ ∃ v, fresh = some v ∧ v.pk = p := by
  obtain ⟨z, hz, hv⟩ := mergeNode_sources l r w ds fresh
  rw [hz] at h
  rcases h with ⟨v, hmem, hp⟩ | h
  · exact (hv v hmem).imp (fun a ↦ .inl ⟨v, a, hp⟩) (fun a ↦ ⟨v, a, hp⟩)
  · exact .inl (.inr h)

theorem NoRootBelow.finish (h : NoRootBelow group t) : NoRootBelow group (Batch.finish t) := by
  match t with
  | .leaf _ _ => exact create _ _
  | .node _ _ [] | .node _ _ [_] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact h

theorem Certified.finish (h : Certified reg vs t) : Certified reg vs (Batch.finish t) := by
  match t with
  | .node _ _ [_] => exact blank h.1 h.2.1
  | .leaf _ _ => exact create h _
  | .node _ _ [] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact h

variable [DecidableEq U]

theorem Stored.splice (h : Stored p (t.splice u m ds)) : Stored p t ∨ Internal m.layers p := by
  induction t with
  | node l r w il ir =>
    have fresh (hs : ∃ v, m.layers.reverse[l.depth]? = some v ∧ v.pk = p) :
        Internal m.layers p := by
      obtain ⟨v, hv, he⟩ := hs
      exact ⟨v, List.mem_reverse.mp (List.mem_of_getElem? hv), he⟩
    simp only [Tree.splice] at h
    split_ifs at h
    · exact .inl h
    · rcases h.mergeNode with (hw | hl | hr) | hv
      · exact .inl (.inl hw)
      · exact .inl (.inr (.inl hl))
      · exact (ir hr).imp_left fun a ↦ .inr (.inr a)
      · exact .inr (fresh hv)
    · rcases h.mergeNode with (hw | hl | hr) | hv
      · exact .inl (.inl hw)
      · exact (il hl).imp_left fun a ↦ .inr (.inl a)
      · exact .inl (.inr (.inr hr))
      · exact .inr (fresh hv)
  | leaf => rw [Tree.splice] at h; split at h <;> contradiction
  | _ => contradiction

theorem unique_splice (ht : t.Unique) (u : U) (m : Patch P) (ds : List P.PK) :
    (t.splice u m ds).Unique := by
  induction t with
  | node l r w il ir =>
    simp only [Tree.splice]
    split_ifs
    · exact ht
    · obtain ⟨_, he⟩ := Tree.mergeNode_shape l (r.splice u m ds) w ds m.layers.reverse[l.depth]?
      rw [he]
      exact ⟨ht.1, ir ht.2.1, by simpa [Tree.Apart] using ht.2.2⟩
    · obtain ⟨_, he⟩ := Tree.mergeNode_shape (l.splice u m ds) r w ds m.layers.reverse[l.depth]?
      rw [he]
      exact ⟨il ht.1, ht.2.1, by simpa [Tree.Apart] using ht.2.2⟩
  | leaf => rw [Tree.splice]; split <;> trivial
  | _ => trivial

theorem unique_finish (h : t.Unique) : (Batch.finish t).Unique := by
  match t with
  | .leaf _ _ => simp [Batch.finish, Tree.createGroup, Tree.Unique, Tree.Apart, Tree.key]
  | .node _ _ [] | .node _ _ [_] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact h

namespace NoRootBelow

private theorem splice_of_children (h : NoRootBelow group t)
    (below : ∀ a : Tree U P, (t.Perfect → a.Perfect ∧ a.depth + 1 = t.depth) →
      ∀ p, group p → ¬ Stored p a → ¬ Stored p (a.splice u m ds)) :
    NoRootBelow group (t.splice u m ds) := by
  cases t with
  | node l r w =>
    simp only [Tree.splice]
    split_ifs
    · exact h
    · obtain ⟨_, he⟩ := Tree.mergeNode_shape l (r.splice u m ds) w ds m.layers.reverse[l.depth]?
      rw [he]
      exact fun p hp ↦ ⟨(h p hp).1, below r (fun a ↦ ⟨a.2.1, congrArg Nat.succ a.2.2.symm⟩)
        p hp (h p hp).2⟩
    · obtain ⟨_, he⟩ := Tree.mergeNode_shape (l.splice u m ds) r w ds m.layers.reverse[l.depth]?
      rw [he]
      exact fun p hp ↦ ⟨below l (fun a ↦ ⟨a.1, rfl⟩) p hp (h p hp).1, (h p hp).2⟩
  | leaf => rw [Tree.splice]; split <;> trivial
  | _ => trivial

theorem splice_empty (h : NoRootBelow group t) (u : U) (pk : P.PK) (ds : List P.PK) :
    NoRootBelow group (t.splice u ⟨pk, []⟩ ds) := by
  apply splice_of_children h
  intro a _ p _ no hs
  obtain ⟨_, hv, _⟩ := hs.splice.resolve_left no
  contradiction

theorem splice (h : NoRootBelow group t) (perfect : t.Perfect) (len : m.layers.length = t.depth)
    (fresh : ∀ v ∈ m.layers.tail, ¬ group v.pk) (u : U) (ds : List P.PK) :
    NoRootBelow group (t.splice u m ds) := by
  apply splice_of_children h
  intro a ha p hp no hs
  obtain ⟨pa, da⟩ := ha perfect
  obtain ⟨q, _ | ⟨v, tail⟩⟩ := m
  · change 0 = t.depth at len
    omega
  · change tail.length + 1 = t.depth at len
    rw [Tree.splice_cons pa v (m := ⟨q, tail⟩) (by change a.depth ≤ tail.length; omega)] at hs
    obtain ⟨k, hk, rfl⟩ := hs.splice.resolve_left no
    exact fresh k hk hp

end NoRootBelow
end Proofs.BeeKEM.Security
