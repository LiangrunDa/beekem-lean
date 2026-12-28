module

public import Proofs.BeeKEM.PPT.Frontier.TreeCombine

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

namespace TreeStack

def splicePart (p ds l r old : Word) : Word :=
  combine l r old ds (chooseFresh p (treeDepth l))

theorem splicePart_value (W : Wire P) (z : Nat) (p : Patch (P z)) (ds : List (P z).PK)
    (l r : Tree (User M) (P z)) (vs : List (Version (P z))) :
    splicePart (patchCode W z p) (keys W z ds) (treeCode W z l) (treeCode W z r)
      (versions W z vs) = treeCode W z (Tree.mergeNode l r vs ds p.layers.reverse[l.depth]?) := by
  rw [splicePart, treeDepth_value, chooseFresh_value, combine_value]

theorem splice_law (W : Wire P) (z : Nat) (x : User M) (a : Patch (P z))
    (ds : List (P z).PK) :
    Law W z (pathOp x.val (W.pk z a.personal) (splicePart (patchCode W z a) (keys W z ds)))
      (fun t ↦ treeCode W z (t.splice x a ds)) Tree.Perfect where
  sub _ _ _ h := ⟨h.1,h.2.1⟩
  empty := path_empty W z x _ _
  tomb u := path_tomb W z x _ _ u
  leaf u p := by
    rw [Tree.splice]
    exact path_leaf W z x a.personal _ u p
  node l r vs _ := by
    simp only [pathOp, branch, packed, left_pair, right_pair, treeMember_value, ite_true,
      splicePart_value, Tree.depth_splice, Tree.splice]
    cases l.key x <;> cases r.key x <;>
      simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, reduceCtorEq,
        ite_false, ite_true, code_node]

theorem versions_reverse (W : Wire P) (z : Nat) (vs : List (Version (P z))) :
    (versions W z vs.reverse).length = (versions W z vs).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.reverse_cons, versions_append, List.length_append, ih, versions_cons, versions_cons]
    have h : (versions W z []).length = 0 := rfl
    omega

theorem versions_take (W : Wire P) (z : Nat) (vs : List (Version (P z))) (d : Nat) :
    (versions W z (vs.reverse.take d)).length ≤ (versions W z vs).length :=
  (length_encList_sublist encBits ((List.take_sublist d vs.reverse).map
    (versionCode W z))).trans_eq (versions_reverse W z vs)

theorem splice_bound (W : Wire P) (z : Nat) (x : User M) (a : Patch (P z))
    (ds : List (P z).PK) (t : Tree (User M) (P z)) (hp : t.Perfect) :
    (treeCode W z (t.splice x a ds)).length ≤ (treeCode W z t).length +
      2 * ((W.pk z a.personal).length + (versions W z (a.layers.reverse.take t.depth)).length) := by
  induction t with
  | empty | tomb => exact Nat.le_add_right _ _
  | leaf u p =>
    rw [Tree.splice, code_leaf_length]
    split <;> rw [code_leaf_length] <;> omega
  | node l r vs il ir =>
    have hl := il hp.1
    have hr := ir hp.2.1
    rw [← hp.2.2] at hr
    have h₁ := merge_length W z l (r.splice x a ds) vs ds a.layers.reverse[l.depth]?
    have h₂ := merge_length W z (l.splice x a ds) r vs ds a.layers.reverse[l.depth]?
    rw [code_node_length] at h₁ h₂
    simp only [Tree.splice, Tree.depth, List.take_add_one, versions_append, List.length_append,
      code_node_length]
    split_ifs <;> first | omega | rw [code_node_length]; omega

theorem splice_length (W : Wire P) (z : Nat) (x : User M) (a : Patch (P z))
    (ds : List (P z).PK) (t : Tree (User M) (P z)) (hp : t.Perfect) :
    (treeCode W z (t.splice x a ds)).length ≤
      (treeCode W z t).length + 2 * (patchCode W z a).length := by
  have b := splice_bound W z x a ds t hp
  have v := versions_take W z a.layers t.depth
  rw [patch_length]
  omega

theorem clear_length (W : Wire P) (z : Nat) (x : User M) (pk : (P z).PK)
    (t : Tree (User M) (P z)) (key : t.key x = some pk) :
    (treeCode W z (t.splice x ⟨pk,[]⟩ [])).length ≤ (treeCode W z t).length := by
  induction t with
  | empty | tomb => contradiction
  | leaf u p =>
    rw [Tree.key] at key
    split at key
    · cases key
      rw [Tree.splice, ite_eq_left (by assumption)]
    · contradiction
  | node l r vs il ir =>
    rw [Tree.key] at key
    have nil : (versions W z []).length = 0 := rfl
    cases hl : l.key x with
    | none =>
      rw [hl, Option.none_or] at key
      have h := ir key
      simp only [Tree.splice, hl, key, reduceCtorEq, ite_false, ite_true, List.reverse_nil,
        List.getElem?_nil, Tree.mergeNode, code_node_length, nil]
      omega
    | some p =>
      rw [hl, Option.some_or] at key
      cases key
      have h := il hl
      simp only [Tree.splice, hl, reduceCtorEq, ite_false, List.reverse_nil, List.getElem?_nil,
        Tree.mergeNode, code_node_length, nil]
      omega

theorem reinsert_length (W : Wire P) (z : Nat) (x : User M) (t : Tree (User M) (P z)) :
    (treeCode W z (Batch.reinsert t x)).length ≤ (treeCode W z t).length := by
  unfold Batch.reinsert
  cases h : t.key x with
  | none => exact le_rfl
  | some p => exact clear_length W z x p t h

end TreeStack

def treeSplice (x : Nat) (p ds t : Word) :=
  scan (pathOp x (left p) (splicePart p ds)) (t.length + 2 * p.length) t

def treeReinsert (x : Nat) (t : Word) :=
  if treeMember x t then treeSplice x (pair (get (treeKey x t) 0) []) [] t else t

theorem treeSplice_value (W : Wire P) (z : Nat) (x : User M) (p : Patch (P z))
    (ds : List (P z).PK) (t : Tree (User M) (P z)) (hp : t.Perfect) :
    treeSplice x.val (patchCode W z p) (keys W z ds) (treeCode W z t) =
      treeCode W z (t.splice x p ds) := by
  have pk : left (patchCode W z p) = W.pk z p.personal := left_pair _ _
  rw [treeSplice, pk]
  exact (splice_law W z x p ds).value t hp _ fun u hu h ↦
    (splice_length W z x p ds u hu).trans (Nat.add_le_add_right h _)

theorem treeReinsert_value (W : Wire P) (z : Nat) (x : User M)
    (t : Tree (User M) (P z)) (hp : t.Perfect) :
    treeReinsert x.val (treeCode W z t) = treeCode W z (Batch.reinsert t x) := by
  rw [treeReinsert, treeMember_value, treeKey_value, keyAt, Batch.reinsert]
  cases t.key x with
  | none => rfl
  | some pk =>
    simp only [Option.isSome_some, ite_true, get, keys, bits_list]
    exact treeSplice_value W z x ⟨pk,[]⟩ [] t hp

variable {x : A → Nat} {p ds t : A → Word}

@[fun_prop] theorem treeSplice_time (hx : ComputableInPolyTime x enc encUnary)
    (hp : ComputableInPolyTime p enc encBits) (hds : ComputableInPolyTime ds enc encBits)
    (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeSplice (x a) (p a) (ds a) (t a)) enc encBits := by
  have bound := unary_add' (length_bits_comp ht) (unary_mul' (.const 2) (length_bits_comp hp))
  apply scan_time
    (f := fun a ↦ pathOp (x a) (left (p a)) (splicePart (p a) (ds a))) bound ht
  intro B i g v l r hg hv hl hr
  apply pathOp_time (attach := fun b ↦ splicePart (p (g b)) (ds (g b)))
    (hx.comp hg) (left_time (hp.comp hg)) hv hl hr
  intro a b w ha hb hw
  exact combine_time ha hb hw (hds.comp hg) (chooseFresh_time (hp.comp hg) (treeDepth_time ha))

@[fun_prop] theorem treeReinsert_time (hx : ComputableInPolyTime x enc encUnary)
    (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeReinsert (x a) (t a)) enc encBits := by
  have pk := get_time (treeKey_time hx ht) (.const 0)
  exact (treeMember_time hx ht).ite
    (treeSplice_time hx (pair_time pk (.const [])) (.const []) ht) ht

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
