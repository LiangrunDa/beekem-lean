module

public import Proofs.BeeKEM.Security.SelectLevelsNamesList

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {U V : Type} (f : U ↪ V)

theorem finish (t : Tree U P) : tree f (Batch.finish t) = Batch.finish (tree f t) := by
  match t with
  | .node _ _ [] | .node _ _ [_] | .node _ _ (_ :: _ :: _) | .empty | .leaf .. | .tomb _ => rfl

variable [DecidableEq U] [DecidableEq V]

theorem pass (t : Tree U P) (xs : List (Message U P)) :
    tree f (Batch.pass t xs) = Batch.pass (tree f t) (xs.map (msg f)) := by
  unfold Batch.pass
  induction xs generalizing t with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.foldl_cons,ih,apply_one]

theorem reinsert (t : Tree U P) (u : U) :
    tree f (Batch.reinsert t u) = Batch.reinsert (tree f t) (f u) := by
  simp only [Batch.reinsert,key]
  cases t.key u
  · rfl
  exact splice ..

theorem reorder (t : Tree U P) (xs : List U) :
    tree f (Batch.reorder t xs) = Batch.reorder (tree f t) (xs.map f) := by
  unfold Batch.reorder
  induction xs generalizing t with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.foldl_cons,ih,reinsert]

theorem reblank (t : Tree U P) (xs : List U) :
    tree f (Batch.reblank t xs) = Batch.reblank (tree f t) (xs.map f) := by
  unfold Batch.reblank
  induction xs generalizing t with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.foldl_cons,ih,remove]

theorem batch (t : Tree U P) (xs : List (Message U P)) :
    tree f (Batch.merge t xs) = Batch.merge (tree f t) (xs.map (msg f)) := by
  simp only [Batch.merge,finish,reblank,reorder,pass,removed,added,erase_dups,retain]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
