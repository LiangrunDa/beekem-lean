module

public import Proofs.BeeKEM.Security.SelectLevelsNamesTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {U V : Type} (f : U ↪ V)

theorem merge_node (l r : Tree U P) (w : List (Version P)) (ds : List P.PK)
    (fresh : Option (Version P)) :
    tree f (Tree.mergeNode l r w ds fresh) = Tree.mergeNode (tree f l) (tree f r) w ds fresh := by
  simp only [Tree.mergeNode,resolve]
  split <;> first | rfl | split <;> first | rfl | split <;> rfl

variable [DecidableEq U] [DecidableEq V]

theorem remove (t : Tree U P) (u : U) :
    tree f (t.removeMember u) = (tree f t).removeMember (f u) := by
  induction t with
  | leaf => simp only [tree,Tree.removeMember,f.injective.eq_iff]; split <;> rfl
  | node a b vs ia ib =>
    have eq := key f (.node a b vs) u
    simp only [tree] at eq
    simp only [tree,Tree.removeMember,eq]
    split <;> simp only [tree,ia,ib]
  | _ => rfl

theorem install (t : Tree U P) (u : U) (w : Patch P) :
    tree f (t.install u w) = (tree f t).install (f u) w := by
  induction t generalizing w with
  | leaf => simp only [tree,Tree.install,f.injective.eq_iff]; split <;> rfl
  | node a b vs ia ib =>
    simp only [tree,Tree.install,key]
    split_ifs <;> simp only [tree,ia,ib]
  | _ => rfl

theorem splice (t : Tree U P) (u : U) (w : Patch P) (ds : List P.PK) :
    tree f (t.splice u w ds) = (tree f t).splice (f u) w ds := by
  induction t with
  | leaf => simp only [tree,Tree.splice,f.injective.eq_iff]; split <;> rfl
  | node a b vs ia ib =>
    simp only [tree,Tree.splice,depth,key]
    split_ifs <;> simp only [tree,merge_node,ia,ib]
  | _ => rfl

theorem apply_msg (t : Tree U P) (a : Message U P) :
    tree f (a.apply t) = (msg f a).apply (tree f t) := by
  cases a <;> simp only [Message.apply,msg,add,remove,install]

theorem apply_one (t : Tree U P) (a : Message U P) :
    tree f (Batch.applyOne t a) = Batch.applyOne (tree f t) (msg f a) := by
  cases a with
  | add =>
    simp only [Batch.applyOne,msg,key]
    split
    · exact add ..
    rfl
  | _ => simp only [Batch.applyOne,msg,remove,splice]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
