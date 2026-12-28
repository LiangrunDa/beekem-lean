module

public import Proofs.BeeKEM.Security.LayerShape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Header

variable {P : Suite} {U L : Type} [DecidableEq L]

abbrev labels (L : Type) [DecidableEq L] : Suite where
  PK := L
  SK := Unit
  DK := Unit
  CT := Unit
  Coins := Unit
  eqPK := inferInstance
  share _ _ := ()
  enc _ _ _ := ()
  dec _ _ := none

def keys (L : Type) [DecidableEq L] : Keys (labels L) where
  sk _ := ()
  symmetry _ _ := rfl

variable (f : P.PK → L)

def version (v : Version P) : Version (labels L) :=
  ⟨f v.pk, f v.focus, v.boxes.map fun p ↦ (f p.1, ())⟩

def patch (m : Patch P) : Patch (labels L) :=
  ⟨f m.personal, m.layers.map (version f)⟩

def message : Message U P → Message U (labels L)
  | .add x p => .add x (f p)
  | .remove x ps => .remove x (ps.map f)
  | .update x m ps => .update x (patch f m) (ps.map f)

def tree : Tree U P → Tree U (labels L)
  | .empty => .empty
  | .tomb x => .tomb x
  | .leaf x p => .leaf x (f p)
  | .node a b vs => .node (tree a) (tree b) (vs.map (version f))

theorem recipients (v : Version P) : (version f v).recipients = v.recipients.map f := by
  simp only [version, Version.recipients, List.map_map, List.map_cons, Function.comp_def]

theorem resolve (t : Tree U P) : (tree f t).resolve = t.resolve.map f := by
  induction t with
  | node a b vs ia ib =>
    match vs with
    | [v] => rfl
    | [] | _ :: _ :: _ => simp only [tree, List.map_cons, List.map_nil, Tree.resolve, ia,
        ib, List.map_append]
  | _ => rfl

theorem depth (t : Tree U P) : (tree f t).depth = t.depth := by
  induction t <;> simp_all only [tree, Tree.depth]

theorem space (t : Tree U P) : (tree f t).space = t.space := by
  induction t <;> simp_all [tree, Tree.space]

theorem vacant (n : Nat) : tree (U := U) f (Tree.vacant n) = Tree.vacant n := by
  induction n <;> simp_all only [tree, Tree.vacant, List.map_nil]

theorem grow (t : Tree U P) : tree f t.grow = (tree f t).grow := by
  rw [Tree.grow, Tree.grow, space, depth]
  split
  · rfl
  · rw [tree, vacant, List.map_nil]

theorem fill (u : U) (p : P.PK) (t : Tree U P) :
    tree f (t.fill u p) = (tree f t).fill u (f p) := by
  induction t with
  | node a b w ia ib =>
    rw [Tree.fill, tree, Tree.fill, space, space]
    split_ifs <;> simp only [tree, List.map_nil, ia, ib]
  | _ => rfl

theorem add (u : U) (p : P.PK) (t : Tree U P) :
    tree f (t.addMember u p) = (tree f t).addMember u (f p) := by
  rw [Tree.addMember, Tree.addMember, grow, fill, grow]

variable [DecidableEq U]

theorem key (u : U) (t : Tree U P) : (tree f t).key u = (t.key u).map f := by
  induction t with
  | leaf => rw [tree, Tree.key, Tree.key]; split <;> rfl
  | node a b w ia ib => rw [tree, Tree.key, Tree.key, ia, ib, Option.map_or]
  | _ => rfl

theorem none_iff (u : U) (t : Tree U P) : (tree f t).key u = none ↔ t.key u = none := by
  rw [key, Option.map_eq_none_iff]

theorem remove (u : U) (t : Tree U P) :
    tree f (t.removeMember u) = (tree f t).removeMember u := by
  induction t with
  | leaf => rw [tree, Tree.removeMember, Tree.removeMember]; split <;> rfl
  | node a b w ia ib =>
    rw [Tree.removeMember, tree, Tree.removeMember]
    rw [← tree, key]
    simp only [Option.map_eq_none_iff]
    split <;> simp only [tree, ia, ib, List.map_nil]
  | _ => rfl

theorem direct (u : U) (t : Tree U P) : (tree f t).direct u = (t.direct u).map f := by
  induction t with
  | leaf => rw [tree, Tree.direct, Tree.direct]; split <;> rfl
  | node a b w ia ib =>
    simp only [tree, Tree.direct, key, Option.map_eq_none_iff, List.map_append, List.map_map]
    split <;> simp only [ia, ib] <;> rfl
  | _ => rfl

theorem sibling (u : U) (j : Nat) (t : Tree U P) :
    siblingAt (tree f t) u j = tree f (siblingAt t u j) := by
  induction t with
  | node a b w ia ib =>
    rw [tree, siblingAt, siblingAt]
    simp only [key, Option.map_eq_none_iff, depth]
    split_ifs <;> first | rfl | assumption
  | _ => rfl

theorem install (u : U) (t : Tree U P) (m : Patch P) :
    tree f (t.install u m) = (tree f t).install u (patch f m) := by
  induction t generalizing m with
  | leaf => rw [tree, Tree.install, Tree.install]; split <;> rfl
  | node a b w ia ib =>
    rw [tree, Tree.install, Tree.install]
    simp only [key, Option.map_eq_none_iff]
    split_ifs <;> simp only [tree, ia, ib, patch, Patch.down, List.map_tail, List.map_take]
  | _ => rfl

theorem apply (t : Tree U P) (m : Message U P) :
    tree f (m.apply t) = (message f m).apply (tree f t) := by
  cases m <;> simp only [message, Message.apply, add, remove, install]

end Proofs.BeeKEM.Security.Live.Header
