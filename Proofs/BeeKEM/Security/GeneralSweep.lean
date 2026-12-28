module

public import Proofs.BeeKEM.Security.GeneralMixed

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {t a b : Tree U P} {w : List (Version P)}
  {M L : Finset U} {x : U} {m : Patch P} {p : P.PK} {N : Network U P} {all : View}

def marked (M : Finset U) : Tree U P → Bool
  | .leaf x _ => decide (x ∈ M)
  | .node l r _ => marked M l || marked M r
  | _ => false

def sweep (M : Finset U) : Tree U P → Tree U P
  | .node l r w => .node (sweep M l) (sweep M r) (if marked M l || marked M r then [] else w)
  | t => t

namespace marked

theorem of_key (hx : x ∈ M) (key : t.key x ≠ none) : marked M t = true := by
  induction t with
  | leaf => simp [Tree.key] at key; simp [marked, ← key, hx]
  | node a b w ia ib =>
    rw [marked, Bool.or_eq_true]
    by_cases ha : a.key x = none
    · exact .inr (ib (by simpa [Tree.key, ha] using key))
    · exact .inl (ia ha)
  | _ => exact (key rfl).elim

theorem singleton (x : U) (t : Tree U P) : marked {x} t = true ↔ t.key x ≠ none := by
  induction t with
  | leaf => simp [marked, Tree.key, eq_comm]
  | node a b w ia ib => simp [marked, ia, ib, Tree.key]; tauto
  | _ => simp [marked, Tree.key]

@[simp] theorem empty (t : Tree U P) : marked ∅ t = false := by
  induction t <;> simp_all [marked]

@[simp] theorem union (M L : Finset U) (t : Tree U P) :
    marked (M ∪ L) t = (marked M t || marked L t) := by
  induction t with
  | node a b w ia ib => simp only [marked, ia, ib]; grind
  | _ => simp [marked]

@[simp] theorem swept (M L : Finset U) (t : Tree U P) : marked M (sweep L t) = marked M t := by
  induction t <;> simp_all [sweep, marked]

@[simp] theorem mergeNode (M : Finset U) (l r : Tree U P) (old : List (Version P))
    (ds : List P.PK) (new : Option (Version P)) :
    marked M (Tree.mergeNode l r old ds new) = (marked M l || marked M r) := by
  obtain ⟨z, he⟩ := Tree.mergeNode_shape l r old ds new
  rw [he, marked]

@[simp] theorem splice (M : Finset U) (t : Tree U P) (x : U) (m : Patch P) (ds : List P.PK) :
    marked M (t.splice x m ds) = marked M t := by
  induction t with
  | leaf => rw [Tree.splice]; split <;> rfl
  | node a b w ia ib => simp only [Tree.splice]; split_ifs <;> simp only [marked, mergeNode, ia, ib]
  | _ => rfl

end marked

namespace sweep

@[simp] theorem key (M : Finset U) (t : Tree U P) (x : U) : (sweep M t).key x = t.key x := by
  induction t <;> simp_all [sweep, Tree.key]

@[simp] theorem depth (M : Finset U) (t : Tree U P) : (sweep M t).depth = t.depth := by
  induction t <;> simp_all [sweep, Tree.depth]

@[simp] theorem space (M : Finset U) (t : Tree U P) : (sweep M t).space = t.space := by
  induction t <;> simp_all [sweep, Tree.space]

theorem perfect (h : t.Perfect) (M : Finset U) : (sweep M t).Perfect := by
  induction t with
  | node a b w ia ib =>
    exact ⟨ia h.1, ib h.2.1, by simpa only [depth] using h.2.2⟩
  | _ => exact h

theorem unique (h : t.Unique) (M : Finset U) : (sweep M t).Unique := by
  induction t with
  | node a b w ia ib =>
    exact ⟨ia h.1, ib h.2.1, by simpa only [Tree.Apart, key] using h.2.2⟩
  | _ => exact h

theorem of_clear (clear : marked M t = false) : sweep M t = t := by
  induction t with
  | node a b w ia ib =>
    simp only [marked, Bool.or_eq_false_iff] at clear
    simp [sweep, clear.1, clear.2, ia clear.1, ib clear.2]
  | _ => rfl

theorem of_marked (dirty : marked M (.node a b w) = true) :
    sweep M (.node a b w) = .node (sweep M a) (sweep M b) [] := by
  rw [marked] at dirty
  rw [sweep, ite_eq_left dirty]

theorem compose (M L : Finset U) (t : Tree U P) :
    sweep M (sweep L t) = sweep (M ∪ L) t := by
  induction t with
  | node a b w ia ib =>
    simp only [sweep, marked.swept, marked.union, ia, ib]
    split_ifs <;> grind
  | _ => rfl

theorem singleton (h : t.Unique) (hx : t.key x = some p) :
    t.splice x ⟨p, []⟩ [] = sweep {x} t := by
  induction t with
  | leaf =>
    simp [Tree.key] at hx
    obtain ⟨rfl, rfl⟩ := hx
    simp [Tree.splice, sweep]
  | node a b w ia ib =>
    rw [of_marked ((marked.singleton x _).mpr (by simp [hx]))]
    cases ha : a.key x with
    | none =>
      have hb : b.key x = some p := by simpa [Tree.key, ha] using hx
      have clear : marked {x} a = false := by simp [← Bool.not_eq_true, marked.singleton, ha]
      simp only [Tree.splice, ha, hb, ↓reduceIte, reduceCtorEq, List.reverse_nil,
        List.getElem?_nil, Tree.mergeNode, ib h.2.1 hb, of_clear clear]
    | some q =>
      have hb := (h.2.2 x).resolve_left (by simp [ha])
      have clear : marked {x} b = false := by simp [← Bool.not_eq_true, marked.singleton, hb]
      have eq : q = p := by simpa [Tree.key, ha] using hx
      subst q
      simp only [Tree.splice, ha, ↓reduceIte, reduceCtorEq, List.reverse_nil,
        List.getElem?_nil, Tree.mergeNode, ia h.1 ha, of_clear clear]
  | _ => contradiction

theorem reinsert (h : t.Unique) (x : U) : Batch.reinsert t x = sweep {x} t := by
  unfold Batch.reinsert
  split
  · rename_i hx
    symm
    apply of_clear
    simp [← Bool.not_eq_true, marked.singleton, hx]
  · exact singleton h ‹_›

theorem reorder (h : t.Unique) (xs : List U) : Batch.reorder t xs = sweep xs.toFinset t := by
  induction xs generalizing t with
  | nil => exact (of_clear (marked.empty t)).symm
  | cons x xs ih =>
    change Batch.reorder (Batch.reinsert t x) xs = _
    rw [reinsert h, ih (unique h _), compose]
    simp

theorem checked (h : Checked N all t) (M : Finset U) : Checked N all (sweep M t) := by
  simpa only [reorder h.unique, Finset.toList_toFinset] using h.reorder M.toList

@[simp] theorem vacant (M : Finset U) (d : Nat) :
    sweep M (Tree.vacant (P := P) d) = Tree.vacant d := by
  induction d <;> simp_all [Tree.vacant, sweep]

theorem grow (M : Finset U) (t : Tree U P) : sweep M t.grow = (sweep M t).grow := by
  unfold Tree.grow
  rw [space]
  split <;> simp [sweep]

theorem fill (M : Finset U) (t : Tree U P) (x : U) (p : P.PK) :
    sweep M (t.fill x p) = (sweep M t).fill x p := by
  induction t with
  | node a b w ia ib =>
    rw [Tree.fill, sweep, Tree.fill, space, space]
    split_ifs <;> simp_all [sweep]
  | _ => rfl

theorem add (M : Finset U) (t : Tree U P) (x : U) (p : P.PK) :
    sweep M (t.addMember x p) = (sweep M t).addMember x p := by
  rw [Tree.addMember, grow, fill, grow, Tree.addMember]

theorem merge_dirty (dirty : (marked M a || marked M b) = true)
    (w : List (Version P)) (ds : List P.PK) (new : Option (Version P)) :
    sweep M (Tree.mergeNode a b w ds new) = .node (sweep M a) (sweep M b) [] := by
  obtain ⟨z, he⟩ := Tree.mergeNode_shape a b w ds new
  rw [he, of_marked dirty]

theorem splice_marked (hx : x ∈ M) (t : Tree U P) (m : Patch P) (ds : List P.PK) :
    sweep M (t.splice x m ds) = (sweep M t).splice x ⟨m.personal, []⟩ [] := by
  induction t with
  | leaf => simp only [Tree.splice, sweep]; split <;> rfl
  | node a b w ia ib =>
    by_cases ha : a.key x = none
    · by_cases hb : b.key x = none
      · simp only [Tree.splice, sweep, key, ha, hb, ↓reduceIte]
      · have mark : (marked M a || marked M (b.splice x m ds)) = true := by
          simp [marked.of_key hx hb]
        simp only [Tree.splice, sweep, key, List.reverse_nil, List.getElem?_nil, ha, hb, ↓reduceIte]
        rw [merge_dirty mark, ib, Tree.mergeNode]
    · have mark : (marked M (a.splice x m ds) || marked M b) = true := by
        simp [marked.of_key hx ha]
      simp only [Tree.splice, sweep, key, List.reverse_nil, List.getElem?_nil, ha, ↓reduceIte]
      rw [merge_dirty mark, ia, Tree.mergeNode]
  | _ => rfl

theorem splice_twice (M : Finset U) (t : Tree U P) (x : U) (m : Patch P) (ds : List P.PK) :
    sweep M ((sweep M t).splice x m ds) = sweep M (t.splice x m ds) := by
  induction t with
  | leaf => rfl
  | node a b w ia ib =>
    by_cases dirty : marked M (.node a b w) = true
    · rw [of_marked dirty]
      rw [marked] at dirty
      simp only [Tree.splice, key]
      split_ifs
      · rw [sweep, sweep, compose, compose, Finset.union_self]
        simp [dirty]
      · rw [merge_dirty (by simpa using dirty : (marked M (sweep M a) ||
            marked M ((sweep M b).splice x m ds)) = true),
          merge_dirty (by simpa using dirty : (marked M a || marked M (b.splice x m ds)) = true),
          ib, compose, Finset.union_self]
      · rw [merge_dirty (by simpa using dirty : (marked M ((sweep M a).splice x m ds) ||
            marked M (sweep M b)) = true),
          merge_dirty (by simpa using dirty : (marked M (a.splice x m ds) || marked M b) = true),
          ia, compose, Finset.union_self]
    · rw [of_clear (Bool.eq_false_iff.mpr dirty)]
  | _ => rfl

end sweep

theorem NoRootBelow.sweep {group : P.PK → Prop} (h : NoRootBelow group t) (M : Finset U) :
    NoRootBelow group (sweep M t) := by
  have sub (b : Tree U P) (p : P.PK) (hs : Stored p (Security.sweep M b)) : Stored p b := by
    induction b with
    | node a b w ia ib =>
      rw [Security.sweep] at hs
      rcases hs with old | ha | hb
      · split at old
        · obtain ⟨_, hv, _⟩ := old; contradiction
        · exact .inl old
      · exact .inr (.inl (ia ha))
      · exact .inr (.inr (ib hb))
    | _ => contradiction
  cases t with
  | node a b w =>
    exact fun p hp ↦ ⟨fun ha ↦ (h p hp).1 (sub a p ha), fun hb ↦ (h p hp).2 (sub b p hb)⟩
  | _ => trivial

theorem Checked.splice_marked (h : Checked N all (sweep M t)) (hx : x ∈ M)
    (hp : Registered N all m.personal) (ds : List P.PK) :
    Checked N all (sweep M (t.splice x m ds)) := by
  rw [sweep.splice_marked hx]
  exact ⟨unique_splice h.unique _ _ _, h.origins.splice_empty hp _ _, h.roots.splice_empty _ _ _⟩

end Proofs.BeeKEM.Security
