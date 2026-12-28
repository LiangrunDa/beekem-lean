module

public import Proofs.BeeKEM.Security.GeneralHeaderTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Header

variable {P : Suite} {U L : Type} [DecidableEq L] {f : P.PK → L}

theorem mergeNode (inj : Function.Injective f) (a b : Tree U P) (w : List (Version P))
    (ds : List P.PK) (fresh : Option (Version P)) :
    tree f (Tree.mergeNode a b w ds fresh) =
      Tree.mergeNode (tree f a) (tree f b) (w.map (version f)) (ds.map f)
        (fresh.map (version f)) := by
  have kept : (w.map (version f)).filter (fun v ↦ v.pk ∉ ds.map f) =
      (w.filter (fun v ↦ v.pk ∉ ds)).map (version f) := by
    rw [List.filter_map]
    congr 2
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, decide_eq_true_eq]
    exact not_congr (List.mem_map_of_injective inj)
  have all (v : Version P) :
      ((tree f a).resolve ++ (tree f b).resolve).all
        (fun p ↦ p ∈ (version f v).recipients) =
      (a.resolve ++ b.resolve).all (fun p ↦ p ∈ v.recipients) := by
    rw [resolve, resolve, ← List.map_append, recipients, List.all_map]
    congr 1
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, decide_eq_true_eq]
    exact List.mem_map_of_injective inj
  cases fresh with
  | none => rfl
  | some v =>
    simp only [Tree.mergeNode, Option.map_some, kept, all]
    cases w.filter (fun v ↦ v.pk ∉ ds) with
    | nil => simp only [List.map_nil]; split <;> rfl
    | cons => rfl

variable [DecidableEq U]

theorem splice (inj : Function.Injective f) (t : Tree U P)
    (x : U) (m : Patch P) (ds : List P.PK) :
    tree f (t.splice x m ds) = (tree f t).splice x (patch f m) (ds.map f) := by
  induction t with
  | leaf => rw [tree, Tree.splice, Tree.splice]; split <;> rfl
  | node a b w ia ib =>
    rw [tree, Tree.splice, Tree.splice]
    have look : (patch f m).layers.reverse[a.depth]? =
        m.layers.reverse[a.depth]?.map (version f) := by
      rw [patch, ← List.map_reverse, List.getElem?_map]
    simp only [key, Option.map_eq_none_iff, depth, look]
    split_ifs <;> simp only [tree, mergeNode inj, ia, ib]
  | _ => rfl

theorem one (inj : Function.Injective f) (t : Tree U P) (m : Message U P) :
    tree f (Batch.applyOne t m) = Batch.applyOne (tree f t) (message f m) := by
  cases m with
  | add =>
    simp only [message, Batch.applyOne, key, Option.map_eq_none_iff]
    split
    · exact add ..
    · rfl
  | remove => exact remove ..
  | update => exact splice inj ..

theorem pass (inj : Function.Injective f) (t : Tree U P) (ms : List (Message U P)) :
    tree f (Batch.pass t ms) = Batch.pass (tree f t) (ms.map (message f)) := by
  induction ms generalizing t with
  | nil => rfl
  | cons m ms ih =>
    change tree f (Batch.pass (Batch.applyOne t m) ms) = _
    rw [ih, one inj]
    rfl

theorem reinsert (inj : Function.Injective f) (t : Tree U P) (x : U) :
    tree f (Batch.reinsert t x) = Batch.reinsert (tree f t) x := by
  rw [Batch.reinsert, Batch.reinsert, key]
  cases t.key x with
  | none => rfl
  | some p => exact splice inj t x ⟨p, []⟩ []

theorem reorder (inj : Function.Injective f) (t : Tree U P) (xs : List U) :
    tree f (Batch.reorder t xs) = Batch.reorder (tree f t) xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    change tree f (Batch.reorder (Batch.reinsert t x) xs) = _
    rw [ih, reinsert inj]
    rfl

theorem reblank (f : P.PK → L) (t : Tree U P) (xs : List U) :
    tree f (Batch.reblank t xs) = Batch.reblank (tree f t) xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    change tree f (Batch.reblank (t.removeMember x) xs) = _
    rw [ih, remove]
    rfl

omit [DecidableEq U] in
theorem finish (f : P.PK → L) (t : Tree U P) :
    tree f (Batch.finish t) = Batch.finish (tree f t) := by
  match t with
  | .node _ _ [_] | .node _ _ [] | .node _ _ (_ :: _ :: _) | .leaf .. | .tomb _ | .empty => rfl

theorem merge (inj : Function.Injective f) (t : Tree U P) (ms : List (Message U P)) :
    tree f (Batch.merge t ms) = Batch.merge (tree f t) (ms.map (message f)) := by
  have added : Message.added ∘ message (U := U) f = Message.added := by
    funext m; cases m <;> rfl
  have removed : Message.removed ∘ message (U := U) f = Message.removed := by
    funext m; cases m <;> rfl
  simp only [Batch.merge, finish, reblank, reorder inj, pass inj, List.filterMap_map, added, removed]

def net (f : P.PK → L) (N : Network U P) : Network U (labels L) where
  dag := N.dag
  creator := N.creator
  initial := f N.initial
  msg := message f ∘ N.msg

theorem materialize (inj : Function.Injective f) (N : Network U P) (s : View) :
    tree f (N.materialize s) = (net f N).materialize s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · conv_lhs => rw [Network.materialize, dite_eq_left hs]
      conv_rhs => rw [Network.materialize, dite_eq_left hs]
      have prev := ih _ (N.dag.prior_lt hs)
      have eq : (net f N).dag = N.dag := rfl
      simp only [eq]
      split
      · rw [apply, prev]; rfl
      · rw [merge inj, prev, Network.payload, List.map_map]
        rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Network.start, Network.start]
      rfl

end Proofs.BeeKEM.Security.Live.Header
