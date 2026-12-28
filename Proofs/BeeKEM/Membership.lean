module

public import Proofs.BeeKEM.Tree

@[expose] public section

namespace Proofs.BeeKEM.Tree

variable {U : Type} {P : Suite} {K : Keys P} {t l r : Tree U P}

def depth : Tree U P → Nat
  | .node l _ _ => l.depth + 1
  | _ => 0

def Perfect : Tree U P → Prop
  | .node l r _ => l.Perfect ∧ r.Perfect ∧ l.depth = r.depth
  | _ => True

def vacant : Nat → Tree U P
  | 0 => .empty
  | n + 1 => .node (vacant n) (vacant n) []

def space : Tree U P → Bool
  | .empty => true
  | .node l r _ => l.space || r.space
  | _ => false

@[simp] theorem depth_vacant (n : Nat) : (vacant (U := U) (P := P) n).depth = n := by
  induction n <;> simp_all [vacant, depth]

@[simp] theorem space_vacant (n : Nat) : (vacant (U := U) (P := P) n).space = true := by
  induction n <;> simp_all [vacant, space]

theorem valid_vacant (n : Nat) : (vacant (U := U) n).Valid K := by
  induction n with
  | zero => trivial
  | succ n ih => exact valid_blank ih ih

theorem perfect_vacant (n : Nat) : (vacant (U := U) (P := P) n).Perfect := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, ih, rfl⟩

def createGroup (u : U) (p : P.PK) : Tree U P := .node (.leaf u p) .empty []

def grow (t : Tree U P) : Tree U P :=
  if t.space then t else .node t (vacant t.depth) []

def fill (u : U) (p : P.PK) : Tree U P → Tree U P
  | .empty => .leaf u p
  | .node a b vs =>
    if b.space then .node a (b.fill u p) []
    else if a.space then .node (a.fill u p) b []
    else .node a b vs
  | x => x

def addMember (t : Tree U P) (u : U) (p : P.PK) : Tree U P :=
  (t.grow.fill u p).grow

theorem grow_space (t : Tree U P) : t.grow.space = true := by
  unfold grow
  split <;> simp_all [space]

theorem valid_grow (ht : t.Valid K) : t.grow.Valid K := by
  unfold grow
  split
  · exact ht
  · exact valid_blank ht (valid_vacant _)

theorem perfect_grow (ht : t.Perfect) : t.grow.Perfect := by
  unfold grow
  split
  · exact ht
  · exact ⟨ht, perfect_vacant _, (depth_vacant _).symm⟩

@[simp] theorem depth_fill (t : Tree U P) (u : U) (p : P.PK) :
    (t.fill u p).depth = t.depth := by
  induction t with
  | node l r w ihl ihr => simp only [fill]; split_ifs <;> simp [depth, ihl]
  | _ => rfl

theorem valid_fill (ht : t.Valid K) (u : U) (p : P.PK) : (t.fill u p).Valid K := by
  induction t with
  | node a b vs ia ib =>
    rw [fill]
    split_ifs
    · exact valid_blank ht.1 (ib ht.2.1)
    · exact valid_blank (ia ht.1) ht.2.1
    · exact ht
  | _ => trivial

theorem perfect_fill (ht : t.Perfect) (u : U) (p : P.PK) : (t.fill u p).Perfect := by
  induction t with
  | node a b vs ia ib =>
    rw [fill]
    split_ifs
    · exact ⟨ht.1, ib ht.2.1, by rw [depth_fill]; exact ht.2.2⟩
    · exact ⟨ia ht.1, ht.2.1, by rw [depth_fill]; exact ht.2.2⟩
    · exact ht
  | _ => trivial

theorem valid_add (ht : t.Valid K) (u : U) (p : P.PK) : (t.addMember u p).Valid K :=
  valid_grow (valid_fill (valid_grow ht) u p)

theorem perfect_add (ht : t.Perfect) (u : U) (p : P.PK) : (t.addMember u p).Perfect :=
  perfect_grow (perfect_fill (perfect_grow ht) u p)

theorem root_add (t : Tree U P) (u : U) (p : P.PK) : (t.addMember u p).root = none := by
  have hs := t.grow_space
  unfold addMember
  generalize t.grow = a at *
  cases a with
  | empty => rfl
  | node l r w =>
    simp only [space, Bool.or_eq_true] at hs
    rw [fill]
    split_ifs <;> unfold grow <;> split <;> first | rfl | grind
  | _ => contradiction

variable [DecidableEq U]

@[simp] theorem key_vacant (n : Nat) (u : U) : (vacant (P := P) n).key u = none := by
  induction n <;> simp_all [vacant, key]

@[simp] theorem key_grow (t : Tree U P) (u : U) : t.grow.key u = t.key u := by
  unfold grow
  split <;> simp [key]

theorem key_fill_other (t : Tree U P) {u x : U} (p : P.PK) (hne : x ≠ u) :
    (t.fill u p).key x = t.key x := by
  induction t with
  | empty => simp [fill, key, hne]
  | node l r w il ir => rw [fill]; split_ifs <;> simp [key, il, ir]
  | _ => rfl

theorem key_fill_self {u : U} (hs : t.space = true) (h : t.key u = none) (p : P.PK) :
    (t.fill u p).key u = some p := by
  induction t with
  | empty => simp [fill, key]
  | node l r w il ir =>
    have hh : l.key u = none ∧ r.key u = none := by
      cases hl : l.key u <;> simp_all [key]
    simp only [space, Bool.or_eq_true] at hs
    rw [fill]
    split_ifs with br bl
    · simp [key, hh.1, ir br hh.2]
    · simp [key, il bl hh.1]
    · exact (hs.elim bl br).elim
  | _ => contradiction

theorem key_add (t : Tree U P) (u x : U) (p : P.PK) (h : t.key u = none) :
    (t.addMember u p).key x = if x = u then some p else t.key x := by
  rw [addMember, key_grow]
  split
  · subst x
    exact key_fill_self t.grow_space (by simpa using h) p
  · rename_i he
    rw [key_fill_other _ _ he, key_grow]

def removeMember (u : U) : Tree U P → Tree U P
  | .leaf a p => if u = a then .tomb a else .leaf a p
  | .node a b vs =>
    if (node a b vs).key u = none then .node a b vs
    else .node (a.removeMember u) (b.removeMember u) []
  | x => x

theorem root_remove {u : U} (h : t.Member u) : (t.removeMember u).root = none := by
  obtain ⟨p, hp⟩ := h
  cases t with
  | leaf a q => simp_all [key, removeMember, root]
  | node => simp [removeMember, hp, root]
  | _ => contradiction

theorem key_remove (t : Tree U P) (u x : U) :
    (t.removeMember u).key x = if x = u then none else t.key x := by
  induction t with
  | leaf a q => rw [removeMember]; split_ifs <;> simp_all [key]
  | node l r w il ir =>
    rw [removeMember]
    split_ifs <;> simp_all [key]
  | _ => simp [removeMember, key]

theorem valid_remove (ht : t.Valid K) (u : U) : (t.removeMember u).Valid K := by
  induction t with
  | leaf => rw [removeMember]; split <;> trivial
  | node l r w il ir =>
    rw [removeMember]
    split
    · exact ht
    · exact valid_blank (il ht.1) (ir ht.2.1)
  | _ => trivial

@[simp] theorem depth_remove (t : Tree U P) (u : U) : (t.removeMember u).depth = t.depth := by
  induction t with
  | leaf => rw [removeMember]; split <;> rfl
  | node l r w il ir => rw [removeMember]; split <;> simp [depth, il]
  | _ => rfl

theorem perfect_remove (ht : t.Perfect) (u : U) : (t.removeMember u).Perfect := by
  induction t with
  | leaf => rw [removeMember]; split <;> trivial
  | node l r w il ir =>
    rw [removeMember]
    split
    · exact ht
    · exact ⟨il ht.1, ir ht.2.1, by rw [depth_remove, depth_remove]; exact ht.2.2⟩
  | _ => trivial

end Proofs.BeeKEM.Tree
