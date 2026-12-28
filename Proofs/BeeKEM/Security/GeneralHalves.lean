module

public import Proofs.BeeKEM.Security.GeneralBatches

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {all : View}
  {x u : U} {t b : Tree U P} {M R : Finset U} {m : Patch P} {k : P.PK} {ds : List P.PK}

def OutsideHalf (u x : U) : Tree U P → Prop
  | .node a b _ => if a.key u = none then b.key x = none else a.key x = none
  | _ => True

theorem OutsideHalf.of_absent (absent : t.key x = none) (u : U) : OutsideHalf u x t := by
  cases t with
  | node =>
    obtain ⟨left, right⟩ := Tree.none_children absent
    rw [OutsideHalf]
    split <;> assumption
  | _ => trivial

def AccountBelow (N : Network U P) (all : View) (x : U) : Tree U P → Prop
  | .node l r _ => Account N all x l ∧ Account N all x r
  | _ => True

theorem Account.below (h : Account N all x t) : AccountBelow N all x t := by
  cases t with
  | node => exact ⟨h.1, h.2.1⟩
  | _ => trivial

namespace AccountBelow

theorem marked_full (h : AccountBelow N all x (sweep M t)) (dirty : marked M t = true) :
    Account N all x (sweep M t) := by
  cases t with
  | node =>
    rw [sweep.of_marked dirty] at h ⊢
    exact Account.blank h.1 h.2
  | _ => trivial

theorem add (h : AccountBelow N all x t) (space : t.space = true) (u : U) (p : P.PK) :
    AccountBelow N all x (t.addMember u p) := by
  have same : t.grow = t := by simp [Tree.grow, space]
  rw [Tree.addMember, same]
  apply Account.below
  apply Account.grow
  cases t with
  | node l r w =>
    rw [Tree.fill]
    split_ifs with right left
    · exact Account.blank h.1 (h.2.fill _ _)
    · exact Account.blank (h.1.fill _ _) h.2
    · simp [Tree.space, right, left] at space
  | _ => trivial

theorem remove (h : AccountBelow N all x t) (u : U) :
    AccountBelow N all x (t.removeMember u) := by
  cases t with
  | node a b w =>
    rw [Tree.removeMember]
    split
    · exact h
    · exact ⟨h.1.remove _, h.2.remove _⟩
  | leaf => rw [Tree.removeMember]; split <;> trivial
  | _ => trivial

theorem reblank (h : AccountBelow N all x t) (xs : List U) :
    AccountBelow N all x (Batch.reblank t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons y _ ih => exact ih (h.remove y)

theorem finish (h : AccountBelow N all x t) : Account N all x (Batch.finish t) := by
  match t with
  | .node _ _ [] | .node _ _ [_] => exact Account.blank h.1 h.2
  | .node _ _ (_ :: _ :: _) => exact ⟨h.1, h.2, by simp⟩
  | .leaf .. => exact Account.blank (by trivial) (by trivial)
  | .empty | .tomb _ => trivial

theorem splice_empty (h : AccountBelow N all x t) (u : U) (p : P.PK) (ds : List P.PK) :
    AccountBelow N all x (t.splice u ⟨p, []⟩ ds) := by
  cases t with
  | leaf => rw [Tree.splice]; split <;> trivial
  | node a b w =>
    simp only [Tree.splice, List.reverse_nil, List.getElem?_nil]
    split_ifs
    · exact h
    · exact ⟨h.1, h.2.splice_empty _ _ _⟩
    · exact ⟨h.1.splice_empty _ _ _, h.2⟩
  | _ => trivial

theorem merge {l r : Tree U P} {w : List (Version P)} {new : Option (Version P)}
    (hl : Account N all x (sweep M l)) (hr : Account N all x (sweep M r)) :
    AccountBelow N all x (sweep M (Tree.mergeNode l r w ds new)) := by
  obtain ⟨z, he⟩ := Tree.mergeNode_shape l r w ds new
  rw [he]
  exact ⟨hl, hr⟩

theorem splice_fills (h : AccountBelow N all x (sweep M t))
    (src : Account N all x (b.install u m)) (dst : Indexed N all (t.splice u m ds))
    (fill : Fills (slots M k (projectOut R b)) (slots M k t))
    (safe : x ∈ R → OutsideHalf u x b) (old : u ∉ M) (live : u ∉ R)
    (pf : b.Perfect) (pt : t.Perfect) (uniq : t.Unique) (mem : b.Member u)
    (len : m.layers.length = b.depth) :
    AccountBelow N all x (sweep M (t.splice u m ds)) := by
  cases b with
  | empty | tomb => obtain ⟨_, he⟩ := mem; contradiction
  | leaf y p =>
    obtain ⟨z, hz⟩ := mem
    rw [Tree.key] at hz
    have hy : y = u := by split at hz <;> simp_all
    subst y
    simp only [projectOut, live, ↓reduceIte] at fill
    cases t <;> simp only [slots, Fills] at fill
    rw [Tree.splice]; split <;> trivial
  | node a d z =>
    rw [projectOut] at fill
    cases t <;> simp only [slots, Fills] at fill
    rename_i l r w
    obtain ⟨q, _ | ⟨v, tail⟩⟩ := m
    · contradiction
    change tail.length + 1 = a.depth + 1 at len
    have la := Nat.succ.inj len
    have ll : tail.length = l.depth := la.trans (by simpa using fill.1.depth)
    let sub : Patch P := ⟨q, tail⟩
    obtain ⟨p, hp⟩ := mem
    cases ha : a.key u with
    | some y =>
      have hu : a.Member u := ⟨y, ha⟩
      obtain ⟨z, hz⟩ := Fills.old (b := projectOut R a) (t := l)
        fill.1 old (projectOut.member live hu)
      simp only [Tree.install, ha, reduceCtorEq, ↓reduceIte, Patch.down, List.tail_cons,
        List.take_succ_cons, List.take_zero] at src
      simp only [Tree.splice, hz, reduceCtorEq, ↓reduceIte] at dst ⊢
      rw [Tree.splice_cons pt.1 v (m := sub) (Nat.le_of_eq ll.symm)] at dst ⊢
      have child := h.1.splice_fills (k := k) src.1 dst.merge_children.1 fill.1
        (fun he ↦ by simpa [OutsideHalf, ha] using safe he) old live pf.1 pt.1 uniq.1 hu la
      exact merge child h.2
    | none =>
      have hu : d.Member u := ⟨p, by simpa [Tree.key, ha] using hp⟩
      obtain ⟨z, hz⟩ := Fills.old (b := projectOut R d) (t := r)
        fill.2 old (projectOut.member live hu)
      have hl := (uniq.2.2 u).resolve_right (by simp [hz])
      simp only [Tree.install, ha, show d.key u = some p by simpa [Tree.key, ha] using hp,
        reduceCtorEq, ↓reduceIte, Patch.down, List.tail_cons, List.take_succ_cons,
        List.take_zero] at src
      simp only [Tree.splice, hl, hz, reduceCtorEq, ↓reduceIte] at dst ⊢
      rw [Tree.splice_cons pt.2.1 v (m := sub) (Nat.le_of_eq (ll.trans pt.2.2).symm)] at dst ⊢
      have child := h.2.splice_fills (k := k) src.2.1 dst.merge_children.2 fill.2
        (fun he ↦ by simpa [OutsideHalf, ha] using safe he) old live pf.2.1 pt.2.1
        uniq.2.1 hu (la.trans pf.2.2)
      exact merge h.1 child

theorem splice_expansion (h : AccountBelow N all x (sweep M t))
    (src : Account N all x (b.install u m)) (dst : Indexed N all (t.splice u m ds))
    (exp : Expansion (slots M k (projectOut R b)) (slots M k t))
    (safe : x ∈ R → OutsideHalf u x b) (old : u ∉ M) (live : u ∉ R)
    (pf : b.Perfect) (space : b.space = true) (pt : t.Perfect) (uniq : t.Unique)
    (mem : b.Member u) (len : m.layers.length = b.depth) :
    AccountBelow N all x (sweep M (t.splice u m ds)) := by
  induction t with
  | node l r w il _ =>
    rw [slots] at exp
    cases exp with
    | same fill => exact h.splice_fills src dst fill safe old live pf pt uniq mem len
    | larger left full =>
      have active := Expansion.old (b := projectOut R b) (t := l) left old
        (projectOut.member live mem)
      obtain ⟨p, hp⟩ := active
      have dirty := Expansion.full (b := projectOut R b) (t := l) left
        (by simpa using space) (by simpa using full)
      have mark : marked M (l.splice u m ds) = true := by simpa only [marked.splice] using dirty
      simp only [Tree.splice, hp, reduceCtorEq, ↓reduceIte] at dst ⊢
      have child := il h.1.below dst.merge_children.1 left pt.1 uniq.1
      exact merge (child.marked_full mark) h.2
  | _ =>
    cases exp with
    | same fill => exact h.splice_fills src dst fill safe old live pf pt uniq mem len

end AccountBelow
end Proofs.BeeKEM.Security
