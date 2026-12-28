module

public import Proofs.BeeKEM.Security.SelectLevelsShareAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {U V : Type} (f : U ↪ V)

def tree : Tree U P → Tree V P
  | .empty => .empty
  | .tomb u => .tomb (f u)
  | .leaf u p => .leaf (f u) p
  | .node l r vs => .node (tree l) (tree r) vs

def msg : Message U P → Message V P
  | .add u p => .add (f u) p
  | .remove u ds => .remove (f u) ds
  | .update u path ds => .update (f u) path ds

theorem depth (t : Tree U P) : (tree f t).depth = t.depth := by
  induction t <;> simp_all [tree,Tree.depth]

theorem space (t : Tree U P) : (tree f t).space = t.space := by
  induction t <;> simp_all [tree,Tree.space]

theorem vacant (n : Nat) : tree f (Tree.vacant (P := P) n) = Tree.vacant n := by
  induction n <;> simp_all [tree,Tree.vacant]

theorem grow (t : Tree U P) : tree f t.grow = (tree f t).grow := by
  simp only [Tree.grow,space,depth]
  split <;> simp [tree,vacant]

theorem fill (t : Tree U P) (u : U) (p : P.PK) :
    tree f (t.fill u p) = (tree f t).fill (f u) p := by
  induction t with
  | node a b vs ia ib =>
    simp only [tree,Tree.fill,space]
    split_ifs <;> simp only [tree,ia,ib]
  | _ => rfl

theorem add (t : Tree U P) (u : U) (p : P.PK) :
    tree f (t.addMember u p) = (tree f t).addMember (f u) p := by
  rw [Tree.addMember,Tree.addMember,grow,fill,grow]

theorem resolve (t : Tree U P) : (tree f t).resolve = t.resolve := by
  induction t with
  | node l r vs il ir =>
    match vs with
    | [] | [_] | _ :: _ :: _ => simp [tree,Tree.resolve,il,ir]
  | _ => rfl

variable [DecidableEq U] [DecidableEq V]

theorem key (t : Tree U P) (u : U) : (tree f t).key (f u) = t.key u := by
  induction t with
  | node _ _ _ il ir => simp only [tree,Tree.key,il,ir]
  | leaf => simp only [tree,Tree.key,f.injective.eq_iff]
  | _ => rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
