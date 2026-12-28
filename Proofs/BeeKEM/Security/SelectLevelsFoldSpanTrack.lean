module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampCausal

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {all : View} {t b l r a d : Tree U P}
  {u x : U} {τ : Tape P} {v : Version P} {w : List (Version P)} {p q : P.PK}
  {M : Finset U} {ds : List P.PK}

structure Begins (N : Network U P) (all : View) (x : U) (p via : P.PK) : Prop where
  path : Route (broadcasts N all) p via
  born : ∀ i ∈ all, ∀ u m ds, N.msg i = .update u m ds →
    ∀ z ∈ m.layers, z.pk = via → x = u ∧ p = m.personal

theorem Begins.personal (sep : SeparatedKeys N ops all) (own : HasPersonal N all x p) :
    Begins N all x p p :=
  ⟨.refl,by
    intro i hi u m ds sent z hz eq
    have mem : z ∈ broadcasts N all := mem_broadcasts.mpr ⟨i,hi,by rwa [sent,Message.versions]⟩
    exact (sep.different.separate p ⟨x,own⟩ ⟨z,mem,eq⟩).elim⟩

def Through (N : Network U P) (all : View) (x : U) (p via goal : P.PK) : Tree U P → Prop
  | .node l r w => Through N all x p via goal l ∧ Through N all x p via goal r ∧
      ∀ v, w = [v] → HasPersonal N all x p → Route (broadcasts N all) via v.pk →
        Route (broadcasts N all) v.pk goal → (l.node r w).key x = some p
  | _ => True

namespace Through

variable {via goal : P.PK}

theorem blank (hl : Through N all x p via goal l) (hr : Through N all x p via goal r) :
    Through N all x p via goal (.node l r []) := ⟨hl, hr, by simp⟩

theorem vacant (n : Nat) : Through N all x p via goal (Tree.vacant n) := by
  induction n with
  | zero => trivial
  | succ _ ih => exact blank ih ih

theorem grow (h : Through N all x p via goal t) : Through N all x p via goal t.grow := by
  unfold Tree.grow
  split
  · exact h
  · exact blank h (vacant _)

theorem fill (h : Through N all x p via goal t) (y : U) (k : P.PK) : Through N all x p via goal (t.fill y k) := by
  induction t with
  | empty => trivial
  | node a b w ia ib =>
    rw [Tree.fill]
    split_ifs
    · exact blank h.1 (ib h.2.1)
    · exact blank (ia h.1) h.2.1
    · exact h
  | _ => exact h

theorem add (h : Through N all x p via goal t) (y : U) (k : P.PK) : Through N all x p via goal (t.addMember y k) :=
  (h.grow.fill y k).grow

theorem remove (h : Through N all x p via goal t) (y : U) : Through N all x p via goal (t.removeMember y) := by
  induction t with
  | leaf => rw [Tree.removeMember]; split <;> trivial
  | node a b w ia ib =>
    rw [Tree.removeMember]
    split
    · exact h
    · exact blank (ia h.1) (ib h.2.1)
  | _ => exact h

theorem reblank (h : Through N all x p via goal t) (xs : List U) : Through N all x p via goal (Batch.reblank t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons y _ ih => exact ih (h.remove y)

theorem finish (h : Through N all x p via goal t) : Through N all x p via goal (Batch.finish t) := by
  match t with
  | .node _ _ [_] => exact blank h.1 h.2.1
  | .leaf .. => exact blank h (by trivial)
  | .node _ _ [] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact h

theorem swept (h : Through N all x p via goal t) (M : Finset U) : Through N all x p via goal (sweep M t) := by
  induction t with
  | node a b w ia ib =>
    by_cases mark : marked M (.node a b w) = true
    · rw [sweep.of_marked mark]
      exact blank (ia h.1) (ib h.2.1)
    · rw [sweep.of_clear (Bool.eq_false_iff.mpr mark)]
      exact h
  | _ => exact h

theorem splice_empty (h : Through N all x p via goal t) (u : U) (k : P.PK) (ds : List P.PK) :
    Through N all x p via goal (t.splice u ⟨k, []⟩ ds) := by
  induction t with
  | leaf => rw [Tree.splice]; split <;> trivial
  | node a b w ia ib =>
    simp only [Tree.splice, List.reverse_nil, List.getElem?_nil]
    split_ifs
    · exact h
    · exact blank h.1 (ib h.2.1)
    · exact blank (ia h.1) h.2.1
  | _ => exact h

end Through

end Proofs.BeeKEM.Security
