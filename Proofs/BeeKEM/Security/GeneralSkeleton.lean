module

public import Proofs.BeeKEM.Security.GeneralReplay
public import Proofs.BeeKEM.CallBound

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {N : Network U P} {t b : Tree U P} {s all : View}
  {k : P.PK} {u : U} {ms : List (Message U P)} {n : Nat}

def NoReadd (N : Network U P) (s : View) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → ∀ x, (N.msg i).Removes x → ¬ (N.msg j).Adds x

theorem NoReadd.subset (h : NoReadd N all) (sub : s ⊆ all) : NoReadd N s :=
  fun i hi j hj ↦ h i (sub hi) j (sub hj)

def skeleton (k : P.PK) : Tree U P → Tree U P
  | .empty => .empty
  | .tomb x => .tomb x
  | .leaf x _ => .leaf x k
  | .node l r _ => .node (skeleton k l) (skeleton k r) []

namespace skeleton

@[simp] theorem seats_eq (k : P.PK) (t : Tree U P) : seats (skeleton k t) = seats t := by
  induction t <;> simp_all [skeleton, seats]

@[simp] theorem depth (k : P.PK) (t : Tree U P) : (skeleton k t).depth = t.depth := by
  induction t <;> simp_all [skeleton, Tree.depth]

@[simp] theorem space (k : P.PK) (t : Tree U P) : (skeleton k t).space = t.space := by
  induction t <;> simp_all [skeleton, Tree.space]

@[simp] theorem vacant (k : P.PK) (d : Nat) :
    skeleton k (Tree.vacant (U := U) d) = Tree.vacant d := by
  induction d <;> simp_all [Tree.vacant, skeleton]

theorem grow (k : P.PK) (t : Tree U P) : skeleton k t.grow = (skeleton k t).grow := by
  unfold Tree.grow
  rw [space]
  split <;> simp [skeleton]

theorem fill (k : P.PK) (t : Tree U P) (x : U) (p : P.PK) :
    skeleton k (t.fill x p) = (skeleton k t).fill x k := by
  induction t with
  | node a b w ia ib =>
    rw [Tree.fill, skeleton, Tree.fill, space, space]
    split_ifs <;> simp [skeleton, ia, ib]
  | _ => rfl

theorem add (k : P.PK) (t : Tree U P) (x : U) (p : P.PK) :
    skeleton k (t.addMember x p) = (skeleton k t).addMember x k := by
  rw [Tree.addMember, grow, fill, grow, Tree.addMember]

theorem mergeNode (k : P.PK) (l r : Tree U P) (old : List (Version P)) (ds : List P.PK)
    (new : Option (Version P)) :
    skeleton k (Tree.mergeNode l r old ds new) = .node (skeleton k l) (skeleton k r) [] := by
  obtain ⟨z, he⟩ := Tree.mergeNode_shape l r old ds new
  rw [he, skeleton]

theorem finish (k : P.PK) (space : t.space = true) :
    skeleton k (Batch.finish t) = skeleton k t := by
  match t with
  | .leaf .. => contradiction
  | .node _ _ [] | .node _ _ [_] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => rfl

variable [DecidableEq U]

@[simp] theorem key_none (k : P.PK) (t : Tree U P) (x : U) :
    (skeleton k t).key x = none ↔ t.key x = none := by
  induction t with
  | node a b w ia ib => simp [skeleton, Tree.key, ia, ib]
  | leaf => simp [skeleton, Tree.key]
  | _ => rfl

theorem remove (k : P.PK) (t : Tree U P) (x : U) :
    skeleton k (t.removeMember x) = (skeleton k t).removeMember x := by
  induction t with
  | leaf => rw [Tree.removeMember, skeleton, Tree.removeMember]; split <;> rfl
  | node a b w ia ib =>
    have eq := key_none k (a.node b w) x
    rw [skeleton] at eq
    rw [Tree.removeMember, skeleton, Tree.removeMember]
    simp only [eq]
    split <;> simp [skeleton, ia, ib]
  | _ => rfl

theorem splice (k : P.PK) (t : Tree U P) (x : U) (m : Patch P) (ds : List P.PK) :
    skeleton k (t.splice x m ds) = skeleton k t := by
  induction t with
  | leaf => rw [Tree.splice]; split <;> rfl
  | node a b w ia ib =>
    simp only [Tree.splice]
    split_ifs <;> simp only [mergeNode, skeleton, ia, ib]
  | _ => rfl

theorem one (h : skeleton k t = skeleton k b) (m : Message U P) :
    skeleton k (Batch.applyOne t m) = skeleton k (Batch.applyOne b m) := by
  cases m with
  | add x p =>
    have eq : t.key x = none ↔ b.key x = none := by rw [← key_none k, h, key_none]
    rw [Batch.applyOne, Batch.applyOne]
    simp only [eq]
    split
    · rw [add, add, h]
    · exact h
  | remove => rw [Batch.applyOne, Batch.applyOne, remove, remove, h]
  | update => rw [Batch.applyOne, Batch.applyOne, splice, splice, h]

theorem pass (h : skeleton k t = skeleton k b) (ms : List (Message U P)) :
    skeleton k (Batch.pass t ms) = skeleton k (Batch.pass b ms) := by
  induction ms generalizing t b with
  | nil => exact h
  | cons a ms ih => exact ih (one h a)

theorem pass_filter (N : Network U P) (k : P.PK) (t : Tree U P) (ids : List Nat) :
    skeleton k (Batch.pass t (ids.map N.msg)) =
      skeleton k (Batch.pass t ((ids.filter fun i ↦ !N.isUpdate i).map N.msg)) := by
  induction ids generalizing t with
  | nil => rfl
  | cons i ids ih =>
    rw [List.filter_cons]
    split
    · exact ih (Batch.applyOne t (N.msg i))
    · rename_i up
      have same : skeleton k (Batch.applyOne t (N.msg i)) = skeleton k t := by
        cases he : N.msg i with
        | update => exact splice _ _ _ _ _
        | _ => simp [Network.isUpdate, he] at up
      exact (pass same (ids.map N.msg)).trans (ih t)

theorem reorder (k : P.PK) (t : Tree U P) (xs : List U) :
    skeleton k (Batch.reorder t xs) = skeleton k t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    refine (ih (Batch.reinsert t x)).trans ?_
    unfold Batch.reinsert
    split
    · rfl
    · exact splice _ _ _ _ _

private theorem no_adds (absent : t.key u = none) (abs : ∀ m ∈ ms, ¬ m.Adds u) :
    (Batch.pass t ms).key u = none := by
  induction ms generalizing t with
  | nil => exact absent
  | cons m ms ih =>
    refine ih ?_ (fun a ha ↦ abs _ (List.mem_cons_of_mem _ ha))
    by_contra present
    have member : (Batch.applyOne t m).Member u := Option.ne_none_iff_exists'.mp present
    rcases ((Batch.one_member t m u).mp member).1 with ⟨p, hp⟩ | ha
    · simp [absent] at hp
    · exact abs _ (List.mem_cons_self ..) ha

private theorem removed (t : Tree U P)
    (stable : ms.Pairwise (fun a b ↦ ∀ x, a.Removes x → ¬ b.Adds x))
    (rem : u ∈ ms.filterMap Message.removed) : (Batch.pass t ms).key u = none := by
  induction ms generalizing t with
  | nil => contradiction
  | cons m ms ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp stable
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp rem
    rcases List.mem_cons.mp ha with rfl | ha
    · have hu : a.Removes u := by cases a <;> simp_all [Message.removed, Message.Removes]
      apply no_adds _ (fun b hb ↦ head b hb u hu)
      by_contra present
      exact ((Batch.one_member _ _ _).mp (Option.ne_none_iff_exists'.mp present)).2 hu
    · exact ih _ tail (List.mem_filterMap.mpr ⟨_, ha, he⟩)

private theorem reblank_eq {xs : List U} (abs : ∀ x ∈ xs, t.key x = none) :
    Batch.reblank t xs = t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    have absent := abs x (List.mem_cons_self ..)
    have eq : t.removeMember x = t := by
      cases t with
      | leaf => simp [Tree.key] at absent; simp [Tree.removeMember, absent]
      | node => simp [Tree.removeMember, absent]
      | _ => rfl
    change Batch.reblank (t.removeMember x) xs = t
    rw [eq]
    exact ih fun y hy ↦ abs _ (List.mem_cons_of_mem _ hy)

theorem merge (k : P.PK) (fit : Fits t n)
    (stable : ms.Pairwise (fun a b ↦ ∀ x, a.Removes x → ¬ b.Adds x)) :
    skeleton k (Batch.merge t ms) = skeleton k (Batch.pass t ms) := by
  unfold Batch.merge
  dsimp only
  rw [finish k (((fit.pass ms).reorder _).reblank _).space, reblank_eq, reorder]
  intro x hx
  rw [Batch.key_reorder]
  exact removed _ stable hx

theorem merge_sort (k : P.PK) (fit : Fits t n) (stable : NoReadd N s) :
    skeleton k (Batch.merge t (s.sort.map N.msg)) =
      skeleton k (Batch.pass t (s.sort.map N.msg)) := by
  apply merge k fit
  rw [List.pairwise_map]
  exact s.sortedLT_sort.pairwise.imp_of_mem
    (fun hi hj ↦ stable _ ((Finset.mem_sort _).mp hi) _ ((Finset.mem_sort _).mp hj))

end skeleton
end Proofs.BeeKEM.Security
