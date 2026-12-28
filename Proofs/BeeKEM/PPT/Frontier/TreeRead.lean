module

public import Proofs.BeeKEM.PPT.Frontier.TreeStack

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

namespace TreeStack

def depthOp (v l _r : Word) : Word :=
  if left v = encUnary 3 then encUnary ((right l).length + 1) else []

def spaceOp (v l r : Word) : Word :=
  if left v = encUnary 3 then
    if right l = [true] then [true] else right r
  else if left v = encUnary 0 then [true] else []

def keyOp (x : Nat) (v l r : Word) : Word :=
  if left v = encUnary 3 then
    if right l = [] then right r else right l
  else if left v = encUnary 2 then
    if encUnary x = left (right v) then one (right (right v)) else []
  else []

def flag (b : Bool) : Word := if b then [true] else []

def keyAt (W : Wire P) (z : Nat) (x : User M) (t : Tree (User M) (P z)) : Word :=
  keys W z (t.key x).toList

theorem one_ne (x : Word) : one x ≠ [] := by
  intro h
  have e := size_one x
  rw [h, List.length_nil] at e
  omega

theorem depth_length (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) :
    t.depth ≤ (treeCode W z t).length := by
  induction t with
  | node l r vs il _ =>
    rw [Tree.depth, code_node_length]
    omega
  | _ => exact Nat.zero_le _

theorem keyAt_length (W : Wire P) (z : Nat) (x : User M) (t : Tree (User M) (P z)) :
    (keyAt W z x t).length ≤ (treeCode W z t).length := by
  induction t with
  | empty | tomb => exact Nat.zero_le _
  | leaf u p =>
    rw [code_leaf_length, keyAt, Tree.key]
    split
    · change (one (W.pk z p)).length ≤ _
      rw [size_one]
      omega
    · exact Nat.zero_le _
  | node l r vs il ir =>
    rw [code_node_length]
    cases ha : l.key x with
    | none =>
      rw [keyAt, Tree.key, ha, Option.none_or]
      exact ir.trans (by omega)
    | some p =>
      rw [keyAt, Tree.key, ha, Option.some_or]
      rw [keyAt, ha] at il
      exact il.trans (by omega)

theorem depth_law (W : Wire P) (z : Nat) (M : Nat) :
    Law W z depthOp (fun t : Tree (User M) _ ↦ encUnary t.depth) (fun _ ↦ True) where
  sub _ _ _ _ := ⟨trivial,trivial⟩
  empty := rfl
  tomb _ := rfl
  leaf _ _ := rfl
  node l r vs _ := by
    simp only [depthOp, branch, left_pair, ite_true, packed, right_pair, size_unary, Tree.depth]

theorem space_law (W : Wire P) (z : Nat) (M : Nat) :
    Law W z spaceOp (fun t : Tree (User M) _ ↦ flag t.space) (fun _ ↦ True) where
  sub _ _ _ _ := ⟨trivial,trivial⟩
  empty := rfl
  tomb _ := rfl
  leaf _ _ := rfl
  node l r vs _ := by
    simp only [spaceOp, branch, left_pair, ite_true, packed, right_pair, Tree.space]
    cases l.space <;> rfl

theorem key_law (W : Wire P) (z : Nat) (x : User M) :
    Law W z (keyOp x.val) (keyAt W z x) (fun _ ↦ True) where
  sub _ _ _ _ := ⟨trivial,trivial⟩
  empty := rfl
  tomb _ := rfl
  leaf u p := by
    have ne : encUnary 2 ≠ encUnary 3 := encUnary.injective.ne (by decide)
    simp only [keyOp, leaf, left_pair, right_pair, ne, ite_false, ite_true,
      encUnary.injective.eq_iff, Fin.val_inj, keyAt, Tree.key]
    split <;> rfl
  node l r vs _ := by
    simp only [keyOp, branch, left_pair, ite_true, packed, right_pair, keyAt, Tree.key]
    cases l.key x with
    | none => rfl
    | some p =>
      change (if one (W.pk z p) = [] then _ else _) = _
      rw [ite_eq_right (one_ne _)]
      rfl

end TreeStack

def treeDepth (t : Word) : Nat := (scan depthOp t.length t).length

def treeSpace (t : Word) : Bool := decide (scan spaceOp t.length t = [true])

def treeKey (x : Nat) (t : Word) : Word := scan (keyOp x) t.length t

def treeMember (x : Nat) (t : Word) : Bool := !decide (treeKey x t = [])

theorem treeDepth_value (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) :
    treeDepth (treeCode W z t) = t.depth := by
  rw [treeDepth, (depth_law W z M).value t trivial _ (fun u _ h ↦ by
    rw [size_unary]; exact (depth_length W z u).trans h), size_unary]

theorem treeSpace_value (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) :
    treeSpace (treeCode W z t) = t.space := by
  have b (u : Tree (User M) (P z)) (_ : True) (h : (treeCode W z u).length ≤
      (treeCode W z t).length) : (flag u.space).length ≤ (treeCode W z t).length := by
    have hu := (size_pos W z u).trans_le h
    cases u.space
    · exact Nat.zero_le _
    · exact hu
  rw [treeSpace, (space_law W z M).value t trivial _ b]
  cases t.space <;> rfl

theorem treeKey_value (W : Wire P) (z : Nat) (x : User M) (t : Tree (User M) (P z)) :
    treeKey x.val (treeCode W z t) = keyAt W z x t :=
  (key_law W z x).value t trivial _ fun u _ h ↦ (keyAt_length W z x u).trans h

theorem treeMember_value (W : Wire P) (z : Nat) (x : User M) (t : Tree (User M) (P z)) :
    treeMember x.val (treeCode W z t) = (t.key x).isSome := by
  rw [treeMember, treeKey_value, keyAt]
  cases t.key x with
  | none => rfl
  | some p =>
    change (!decide (one (W.pk z p) = [])) = true
    simp [one_ne]

variable {t : A → Word} {x : A → Nat}

@[fun_prop] theorem treeDepth_time (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeDepth (t a)) enc encUnary := by
  apply length_bits_comp
  apply scan_time (f := fun _ ↦ depthOp) (length_bits_comp ht) ht
  intro B i g v l r _ hv hl _
  exact ((left_time hv).decide_eq' (.const (encUnary 3))).ite_decide
    (unary_time (unary_add' (length_bits_comp (right_time hl)) (.const 1))) (.const [])

@[fun_prop] theorem treeSpace_time (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeSpace (t a)) enc encBool := by
  suffices h : ComputableInPolyTime (fun a ↦ scan spaceOp (t a).length (t a)) enc encBits from
    h.decide_eq' (.const [true])
  apply scan_time (f := fun _ ↦ spaceOp) (length_bits_comp ht) ht
  intro B i g v l r _ hv hl hr
  have node := ((right_time hl).decide_eq' (.const [true])).ite_decide (.const [true])
    (right_time hr)
  have tag := left_time hv
  exact (tag.decide_eq' (.const (encUnary 3))).ite_decide node
    ((tag.decide_eq' (.const (encUnary 0))).ite_decide (.const [true]) (.const []))

@[fun_prop] theorem treeKey_time (hx : ComputableInPolyTime x enc encUnary)
    (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeKey (x a) (t a)) enc encBits := by
  apply scan_time (f := fun a ↦ keyOp (x a)) (length_bits_comp ht) ht
  intro B i g v l r hg hv hl hr
  have node := ((right_time hl).decide_eq' (.const [])).ite_decide (right_time hr) (right_time hl)
  have tag := left_time hv
  have val := right_time hv
  have pick := ((unary_time (hx.comp hg)).decide_eq' (left_time val)).ite_decide
    (one_time (right_time val)) (.const [])
  exact (tag.decide_eq' (.const (encUnary 3))).ite_decide node
    ((tag.decide_eq' (.const (encUnary 2))).ite_decide pick (.const []))

@[fun_prop] theorem treeMember_time (hx : ComputableInPolyTime x enc encUnary)
    (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeMember (x a) (t a)) enc encBool :=
  bool_not.comp ((treeKey_time hx ht).decide_eq' (.const []))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
