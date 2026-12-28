module

public import Proofs.BeeKEM.PPT.Frontier.TreeGrow

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

namespace TreeStack

def removeOp (x : Nat) (v l r : Word) : Word :=
  if left v = encUnary 3 then
    let t := join (left l) (left r) (right v)
    if treeMember x t then join (right l) (right r) [] else t
  else if treeMember x (one v) then one (tomb x) else one v

theorem remove_length (W : Wire P) (z : Nat) (x : User M)
    (t : Tree (User M) (P z)) :
    (treeCode W z (t.removeMember x)).length ≤ (treeCode W z t).length := by
  induction t with
  | empty | tomb => exact le_rfl
  | leaf u p =>
    rw [Tree.removeMember]
    split
    · rw [code_tomb_length, code_leaf_length]
      omega
    · exact le_rfl
  | node l r vs il ir =>
    have hv : (versions W z []).length = 0 := rfl
    rw [Tree.removeMember]
    split
    · exact le_rfl
    · rw [code_node_length, code_node_length]
      omega

theorem remove_law (W : Wire P) (z : Nat) (x : User M) :
    Law W z (removeOp x.val) (fun t ↦ treeCode W z (t.removeMember x)) (fun _ ↦ True) where
  sub _ _ _ _ := ⟨trivial,trivial⟩
  empty := by
    change (if treeMember x.val (treeCode W z (.empty : Tree (User M) _)) then _ else _) = _
    rw [treeMember_value]
    rfl
  tomb a := by
    change (if treeMember x.val (treeCode W z (.tomb a)) then _ else _) = _
    rw [treeMember_value]
    rfl
  leaf a p := by
    change (if treeMember x.val (treeCode W z (.leaf a p)) then _ else _) = _
    rw [treeMember_value, Tree.key, Tree.removeMember]
    split
    · subst a
      rfl
    · rfl
  node l r vs _ := by
    simp only [removeOp, branch, left_pair, ite_true, packed, right_pair, ← code_node,
      treeMember_value]
    rw [Tree.removeMember]
    cases (Tree.node l r vs).key x with
    | none => rfl
    | some p =>
      simp only [Option.isSome_some, reduceCtorEq, ite_true, ite_false]
      rw [code_node]
      rfl

def finishOp (v l r : Word) : Word :=
  if left v = encUnary 3 then
    join (left l) (left r) (if len (right v) = 1 then [] else right v)
  else if left v = encUnary 2 then join (one v) (one blank) [] else one v

theorem finish_length (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) :
    (treeCode W z (Batch.finish t)).length ≤ (treeCode W z t).length + 18 := by
  match t with
  | .leaf u p =>
    change (treeCode W z (Tree.createGroup u p)).length ≤ _
    rw [Tree.createGroup, code_node_length, code_empty_length]
    have hv : (versions W z []).length = 0 := rfl
    omega
  | .node l r [v] =>
    change (treeCode W z (.node l r [])).length ≤ _
    rw [code_node_length, code_node_length]
    have hv : (versions W z []).length = 0 := rfl
    omega
  | .node _ _ [] | .node _ _ (_ :: _ :: _) | .tomb _ | .empty =>
    exact Nat.le_add_right _ _

theorem finish_law (W : Wire P) (z M : Nat) :
    Law W z finishOp (fun t : Tree (User M) _ ↦ treeCode W z (Batch.finish t))
      (fun _ ↦ True) where
  sub _ _ _ _ := ⟨trivial,trivial⟩
  empty := rfl
  tomb _ := rfl
  leaf u p := treeCreate_value W z u p
  node l r vs _ := by
    have h : len (versions W z vs) = vs.length := by
      rw [len, versions, bits_list, List.length_map]
    simp only [finishOp, branch, left_pair, ite_true, packed, right_pair, h]
    match vs with
    | [] | [_] | _ :: _ :: _ =>
      simp only [Batch.finish, code_node]
      rfl

end TreeStack

def treeRemove (x : Nat) (t : Word) := scan (removeOp x) t.length t

def treeFinish (t : Word) := scan finishOp (t.length + 18) t

theorem treeRemove_value (W : Wire P) (z : Nat) (x : User M) (t : Tree (User M) (P z)) :
    treeRemove x.val (treeCode W z t) = treeCode W z (t.removeMember x) :=
  (remove_law W z x).value t trivial _ fun u _ h ↦ (remove_length W z x u).trans h

theorem treeFinish_value (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) :
    treeFinish (treeCode W z t) = treeCode W z (Batch.finish t) :=
  (finish_law W z M).value t trivial _ fun u _ h ↦
    (finish_length W z u).trans (Nat.add_le_add_right h _)

variable {t : A → Word} {x : A → Nat}

@[fun_prop] theorem treeRemove_time (hx : ComputableInPolyTime x enc encUnary)
    (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeRemove (x a) (t a)) enc encBits := by
  apply scan_time (f := fun a ↦ removeOp (x a)) (length_bits_comp ht) ht
  intro B i g v l r hg hv hl hr
  have ax := hx.comp hg
  have old := join_time (left_time hl) (left_time hr) (right_time hv)
  have new := join_time (right_time hl) (right_time hr) (.const [])
  have node := (treeMember_time ax old).ite new old
  have tomb := one_time (pair_time (.const (encUnary 1)) (unary_time ax))
  have tip := (treeMember_time ax (one_time hv)).ite tomb (one_time hv)
  exact ((left_time hv).decide_eq' (.const (encUnary 3))).ite_decide node tip

@[fun_prop] theorem treeFinish_time (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeFinish (t a)) enc encBits := by
  apply scan_time (f := fun _ ↦ finishOp) (unary_add' (length_bits_comp ht) (.const 18)) ht
  intro B i g v l r _ hv hl hr
  have tag := left_time hv
  have vs := right_time hv
  have root := ((len_time vs).decide_eq' (.const 1)).ite_decide (.const []) vs
  have node := join_time (left_time hl) (left_time hr) root
  have make := join_time (one_time hv) (.const (one blank)) (.const [])
  exact (tag.decide_eq' (.const (encUnary 3))).ite_decide node
    ((tag.decide_eq' (.const (encUnary 2))).ite_decide make (one_time hv))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
