module

public import Proofs.BeeKEM.PPT.Frontier.TreePaths

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

namespace TreeStack

def pathOp (x : Nat) (pk : Word) (attach : Op) (v l r : Word) : Word :=
  if left v = encUnary 3 then
    if treeMember x (left l) then attach (right l) (left r) (right v)
    else if treeMember x (left r) then attach (left l) (right r) (right v)
    else join (left l) (left r) (right v)
  else if treeMember x (one v) then one (leaf x pk) else one v

theorem path_empty (W : Wire P) (z : Nat) (x : User M) (pk : Word) (attach : Op) :
    pathOp x.val pk attach blank [] [] = treeCode W z (.empty : Tree (User M) _) := by
  change (if treeMember x.val (treeCode W z (.empty : Tree (User M) _)) then _ else _) = _
  rw [treeMember_value]
  rfl

theorem path_tomb (W : Wire P) (z : Nat) (x : User M) (pk : Word) (attach : Op) (u : User M) :
    pathOp x.val pk attach (tomb u.val) [] [] = treeCode W z (.tomb u) := by
  change (if treeMember x.val (treeCode W z (.tomb u)) then _ else _) = _
  rw [treeMember_value]
  rfl

theorem path_leaf (W : Wire P) (z : Nat) (x : User M) (pk : (P z).PK) (attach : Op)
    (u : User M) (p : (P z).PK) :
    pathOp x.val (W.pk z pk) attach (leaf u.val (W.pk z p)) [] [] =
      treeCode W z (if x = u then .leaf u pk else .leaf u p) := by
  change (if treeMember x.val (treeCode W z (.leaf u p)) then _ else _) = _
  rw [treeMember_value, Tree.key]
  split
  · subst u
    rfl
  · rfl

theorem pathOp_time {x : A → Nat} {pk v l r : A → Word} {attach : A → Op}
    (hx : ComputableInPolyTime x enc encUnary) (hp : ComputableInPolyTime pk enc encBits)
    (hv : ComputableInPolyTime v enc encBits) (hl : ComputableInPolyTime l enc encBits)
    (hr : ComputableInPolyTime r enc encBits)
    (ha : ∀ {a b w : A → Word}, ComputableInPolyTime a enc encBits →
      ComputableInPolyTime b enc encBits → ComputableInPolyTime w enc encBits →
      ComputableInPolyTime (fun j ↦ attach j (a j) (b j) (w j)) enc encBits) :
    ComputableInPolyTime (fun j ↦ pathOp (x j) (pk j) (attach j) (v j) (l j) (r j))
      enc encBits := by
  have a := left_time hl
  have b := left_time hr
  have w := right_time hv
  have old := join_time a b w
  have atR := (treeMember_time hx b).ite (ha a (right_time hr) w) old
  have atL := (treeMember_time hx a).ite (ha (right_time hl) b w) atR
  have tip := (treeMember_time hx (one_time hv)).ite (one_time (leaf_time hx hp)) (one_time hv)
  exact ((left_time hv).decide_eq' (.const (encUnary 3))).ite_decide atL tip

def installPart (d : Nat) (a l r _old : Word) : Word :=
  let offset := d - (treeDepth l + 1)
  join l r (encList encBits (((list (right a)).drop offset).take 1))

def atDepth {V : Suite} (a : Patch V) (d k : Nat) : Patch V :=
  {a with layers := a.layers.drop (d - k)}

theorem atDepth_down {V : Suite} (a : Patch V) (d k : Nat) (le : k + 1 ≤ d) :
    (atDepth a d (k+1)).down = atDepth a d k := by
  have e : d - (k + 1) + 1 = d - k := by omega
  simp only [atDepth, Patch.down, List.tail_drop, e]

theorem installPart_value (W : Wire P) (z : Nat) (d : Nat) (a : Patch (P z))
    (l r : Tree (User M) (P z)) (old : Word) :
    installPart d (patchCode W z a) (treeCode W z l) (treeCode W z r) old =
      treeCode W z (.node l r ((atDepth a d (l.depth+1)).layers.take 1)) := by
  simp only [installPart, treeDepth_value, patchCode, right_pair, bits_list, atDepth, code_node,
    versions, List.map_take, List.map_drop]

theorem install_law (W : Wire P) (z : Nat) (x : User M) (a : Patch (P z)) (d : Nat) :
    Law W z (pathOp x.val (W.pk z a.personal) (installPart d (patchCode W z a)))
      (fun t ↦ treeCode W z (t.install x (atDepth a d t.depth)))
      (fun t ↦ t.Perfect ∧ t.depth ≤ d) where
  sub l r vs h := by
    have eq := h.1.2.2
    have le : l.depth + 1 ≤ d := h.2
    exact ⟨⟨h.1.1,by omega⟩,⟨h.1.2.1,by omega⟩⟩
  empty := path_empty W z x _ _
  tomb u := path_tomb W z x _ _ u
  leaf u p := by
    rw [Tree.install]
    exact path_leaf W z x a.personal _ u p
  node l r vs h := by
    have eq := h.1.2.2
    have le : l.depth + 1 ≤ d := h.2
    simp only [pathOp, branch, packed, left_pair, right_pair, treeMember_value, ite_true,
      Tree.depth, installPart_value, Tree.depth_install]
    rw [Tree.install, atDepth_down a _ _ le, ← eq]
    cases l.key x <;> cases r.key x <;>
      simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, reduceCtorEq,
        ite_false, ite_true, code_node]

theorem versions_append (W : Wire P) (z : Nat) (vs ws : List (Version (P z))) :
    versions W z (vs ++ ws) = versions W z vs ++ versions W z ws := by
  rw [versions, List.map_append, encList_append]
  rfl

theorem patch_length (W : Wire P) (z : Nat) (a : Patch (P z)) :
    (patchCode W z a).length = 2 * (W.pk z a.personal).length + 1 +
      (versions W z a.layers).length := size_pair _ _

theorem down_length (W : Wire P) (z : Nat) (a : Patch (P z)) :
    (patchCode W z a.down).length + (versions W z (a.layers.take 1)).length =
      (patchCode W z a).length := by
  have eq : (versions W z (a.layers.take 1)).length + (versions W z a.layers.tail).length =
      (versions W z a.layers).length := by
    rw [← List.length_append, ← versions_append]
    cases a.layers <;> rfl
  simp only [patch_length, Patch.down]
  omega

theorem install_length (W : Wire P) (z : Nat) (x : User M) (a : Patch (P z))
    (t : Tree (User M) (P z)) :
    (treeCode W z (t.install x a)).length ≤
      (treeCode W z t).length + 2 * (patchCode W z a).length := by
  induction t generalizing a with
  | empty | tomb => exact Nat.le_add_right _ _
  | leaf u p =>
    rw [Tree.install, code_leaf_length, patch_length]
    split <;> rw [code_leaf_length] <;> omega
  | node l r vs il ir =>
    have hl := il a.down
    have hr := ir a.down
    have h := down_length W z a
    rw [Tree.install]
    split_ifs <;> simp only [code_node_length] <;> omega

theorem atDepth_length (W : Wire P) (z : Nat) (a : Patch (P z)) (d k : Nat) :
    (patchCode W z (atDepth a d k)).length ≤ (patchCode W z a).length := by
  rw [patch_length, patch_length, atDepth]
  exact Nat.add_le_add_left
    (length_encList_sublist encBits ((List.drop_sublist _ _).map (versionCode W z))) _

theorem installPart_time {d : A → Nat} {p l r w : A → Word}
    (hd : ComputableInPolyTime d enc encUnary) (hp : ComputableInPolyTime p enc encBits)
    (hl : ComputableInPolyTime l enc encBits) (hr : ComputableInPolyTime r enc encBits) :
    ComputableInPolyTime (fun a ↦ installPart (d a) (p a) (l a) (r a) (w a)) enc encBits := by
  have offset := unary_sub' hd (unary_add' (treeDepth_time hl) (.const 1))
  have vs := (Decoder.list Decoder.bits).computableInPolyTime.comp (right_time hp)
  have keep := listTakeWithInput (listDropWithInput vs offset) (.const 1)
  exact join_time hl hr (keep.of_enc_eq fun _ ↦ rfl)

end TreeStack

def treeInstall (x : Nat) (p t : Word) :=
  scan (pathOp x (left p) (installPart (treeDepth t) p)) (t.length + 2 * p.length) t

theorem treeInstall_value (W : Wire P) (z : Nat) (x : User M) (p : Patch (P z))
    (t : Tree (User M) (P z)) (hp : t.Perfect) :
    treeInstall x.val (patchCode W z p) (treeCode W z t) = treeCode W z (t.install x p) := by
  have b (u : Tree (User M) (P z)) (_ : u.Perfect ∧ u.depth ≤ t.depth)
      (h : (treeCode W z u).length ≤ (treeCode W z t).length) :
      (treeCode W z (u.install x (atDepth p t.depth u.depth))).length ≤
        (treeCode W z t).length + 2 * (patchCode W z p).length :=
    (install_length W z x _ u).trans
      (Nat.add_le_add h (Nat.mul_le_mul_left _ (atDepth_length W z p _ _)))
  have pk : left (patchCode W z p) = W.pk z p.personal := left_pair _ _
  rw [treeInstall, pk, treeDepth_value, (install_law W z x p t.depth).value t ⟨hp, le_rfl⟩ _ b]
  simp only [atDepth, Nat.sub_self, List.drop_zero]

@[fun_prop] theorem treeInstall_time {x : A → Nat} {p t : A → Word}
    (hx : ComputableInPolyTime x enc encUnary) (hp : ComputableInPolyTime p enc encBits)
    (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeInstall (x a) (p a) (t a)) enc encBits := by
  have bound := unary_add' (length_bits_comp ht) (unary_mul' (.const 2) (length_bits_comp hp))
  apply scan_time
    (f := fun a ↦ pathOp (x a) (left (p a)) (installPart (treeDepth (t a)) (p a))) bound ht
  intro B i g v l r hg hv hl hr
  apply pathOp_time (attach := fun b ↦ installPart (treeDepth (t (g b))) (p (g b)))
    (hx.comp hg) (left_time (hp.comp hg)) hv hl hr
  intro a b w ha hb _
  exact installPart_time (treeDepth_time (ht.comp hg)) (hp.comp hg) ha hb

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
