module

public import Proofs.BeeKEM.PPT.Frontier.TreeRead

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

namespace TreeStack

def versionKeys (vs : Word) : Word := encList encBits ((list vs).map left)

def resolveOp (v l r : Word) : Word :=
  if left v = encUnary 3 then
    if len (right v) = 1 then versionKeys (right v) else right l ++ right r
  else if left v = encUnary 2 then one (right (right v)) else []

def directOp (x : Nat) (v l r : Word) : Word :=
  if left v = encUnary 3 then
    versionKeys (right v) ++ (if treeMember x (left l) then right l else right r)
  else treeKey x (one v)

theorem versionKeys_value (W : Wire P) (z : Nat) (vs : List (Version (P z))) :
    versionKeys (versions W z vs) = keys W z (vs.map Version.pk) := by
  simp only [versionKeys, versions, bits_list, keys, List.map_map, Function.comp_def,
    versionCode, left_pair]

theorem versionKeys_length (W : Wire P) (z : Nat) (vs : List (Version (P z))) :
    (keys W z (vs.map Version.pk)).length ≤ (versions W z vs).length := by
  induction vs with
  | nil => exact le_rfl
  | cons v vs ih =>
    simp only [keys, versions, List.map_cons, encList_cons, List.length_append,
      length_delimit, encBits_apply] at ih ⊢
    simp only [versionCode, size_pair] at ih ⊢
    omega

theorem keys_append (W : Wire P) (z : Nat) (ps qs : List (P z).PK) :
    keys W z (ps ++ qs) = keys W z ps ++ keys W z qs := by
  rw [keys, List.map_append, encList_append]
  rfl

theorem resolve_length (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) :
    (keys W z t.resolve).length ≤ (treeCode W z t).length := by
  induction t with
  | empty | tomb => exact Nat.zero_le _
  | leaf u p =>
    change (one (W.pk z p)).length ≤ _
    rw [size_one, code_leaf_length]
    omega
  | node l r vs il ir =>
    rw [code_node_length]
    have hv := versionKeys_length W z vs
    match vs with
    | [v] =>
      change (keys W z ([v].map Version.pk)).length ≤ _
      omega
    | [] | _ :: _ :: _ =>
      simp [Tree.resolve, keys_append, List.length_append]
      omega

theorem direct_length (W : Wire P) (z : Nat) (x : User M) (t : Tree (User M) (P z)) :
    (keys W z (t.direct x)).length ≤ (treeCode W z t).length := by
  induction t with
  | empty | tomb => exact Nat.zero_le _
  | leaf u p =>
    rw [Tree.direct, code_leaf_length]
    split
    · change (one (W.pk z p)).length ≤ _
      rw [size_one]
      omega
    · exact Nat.zero_le _
  | node l r vs il ir =>
    rw [Tree.direct, keys_append, List.length_append, code_node_length]
    have h := versionKeys_length W z vs
    split <;> omega

theorem resolve_law (W : Wire P) (z : Nat) (M : Nat) :
    Law W z resolveOp (fun t : Tree (User M) _ ↦ keys W z t.resolve) (fun _ ↦ True) where
  sub _ _ _ _ := ⟨trivial,trivial⟩
  empty := rfl
  tomb _ := rfl
  leaf u p := by
    have ne : encUnary 2 ≠ encUnary 3 := encUnary.injective.ne (by decide)
    simp only [resolveOp, leaf, left_pair, right_pair, ne, ite_false, ite_true]
    rfl
  node l r vs _ := by
    have h : len (versions W z vs) = vs.length := by
      rw [len, versions, bits_list, List.length_map]
    simp only [resolveOp, branch, left_pair, ite_true, right_pair, h, versionKeys_value, packed]
    match vs with
    | [v] => rfl
    | [] | _ :: _ :: _ =>
      simp only [Tree.resolve, keys_append]
      rfl

theorem key_direct_leaf (W : Wire P) (z : Nat) (x u : User M) (p : (P z).PK) :
    keyAt W z x (.leaf u p) = keys W z ((Tree.leaf u p).direct x) := by
  rw [keyAt, Tree.key, Tree.direct]
  split <;> rfl

theorem direct_law (W : Wire P) (z : Nat) (x : User M) :
    Law W z (directOp x.val) (fun t ↦ keys W z (t.direct x)) (fun _ ↦ True) where
  sub _ _ _ _ := ⟨trivial,trivial⟩
  empty := treeKey_value W z x .empty
  tomb u := treeKey_value W z x (.tomb u)
  leaf u p := (treeKey_value W z x (.leaf u p)).trans (key_direct_leaf W z x u p)
  node l r vs _ := by
    simp only [directOp, branch, left_pair, ite_true, right_pair, packed, versionKeys_value,
      treeMember_value, Tree.direct, keys_append]
    cases l.key x <;> rfl

theorem versionKeys_time {v : A → Word} (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a ↦ versionKeys (v a)) enc encBits := by
  have ls := (Decoder.list Decoder.bits).computableInPolyTime.comp hv
  exact (mapWith (left_time (ComputableInPolyTime.snd enc encBits)) id' ls).of_enc_eq fun _ ↦ rfl

end TreeStack

def treeResolve (t : Word) := scan resolveOp t.length t

def treeDirect (x : Nat) (t : Word) := scan (directOp x) t.length t

theorem treeResolve_value (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) :
    treeResolve (treeCode W z t) = keys W z t.resolve :=
  (resolve_law W z M).value t trivial _ fun u _ h ↦ (resolve_length W z u).trans h

theorem treeDirect_value (W : Wire P) (z : Nat) (x : User M) (t : Tree (User M) (P z)) :
    treeDirect x.val (treeCode W z t) = keys W z (t.direct x) :=
  (direct_law W z x).value t trivial _ fun u _ h ↦ (direct_length W z x u).trans h

variable {t : A → Word} {x : A → Nat}

@[fun_prop] theorem treeResolve_time (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeResolve (t a)) enc encBits := by
  apply scan_time (f := fun _ ↦ resolveOp) (length_bits_comp ht) ht
  intro B i g v l r _ hv hl hr
  have tag := left_time hv
  have vs := right_time hv
  have node := ((len_time vs).decide_eq' (.const 1)).ite_decide (versionKeys_time vs)
    (bitsAppend (right_time hl) (right_time hr))
  exact (tag.decide_eq' (.const (encUnary 3))).ite_decide node
    ((tag.decide_eq' (.const (encUnary 2))).ite_decide (one_time (right_time vs)) (.const []))

@[fun_prop] theorem treeDirect_time (hx : ComputableInPolyTime x enc encUnary)
    (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeDirect (x a) (t a)) enc encBits := by
  apply scan_time (f := fun a ↦ directOp (x a)) (length_bits_comp ht) ht
  intro B i g v l r hg hv hl hr
  have member := treeMember_time (hx.comp hg) (left_time hl)
  have next := member.ite (right_time hl) (right_time hr)
  have node := bitsAppend (versionKeys_time (right_time hv)) next
  exact ((left_time hv).decide_eq' (.const (encUnary 3))).ite_decide node
    (treeKey_time (hx.comp hg) (one_time hv))

namespace TreeStack

def siblingOp (x j : Nat) (v l r : Word) : Word :=
  if left v = encUnary 3 then
    if j = treeDepth (left l) then
      treeResolve (if treeMember x (left l) then left r else left l)
    else if treeMember x (left l) then right l else right r
  else []

theorem sibling_length (W : Wire P) (z : Nat) (x : User M) (j : Nat)
    (t : Tree (User M) (P z)) :
    (keys W z (siblingAt t x j).resolve).length ≤ (treeCode W z t).length := by
  induction t with
  | empty | tomb | leaf => exact Nat.zero_le _
  | node l r vs il ir =>
    rw [siblingAt, code_node_length]
    have rl := resolve_length W z l
    have rr := resolve_length W z r
    split_ifs <;> omega

theorem sibling_law (W : Wire P) (z : Nat) (x : User M) (j : Nat) :
    Law W z (siblingOp x.val j) (fun t ↦ keys W z (siblingAt t x j).resolve)
      (fun _ ↦ True) where
  sub _ _ _ _ := ⟨trivial,trivial⟩
  empty := rfl
  tomb _ := rfl
  leaf _ _ := rfl
  node l r vs _ := by
    simp only [siblingOp, branch, left_pair, ite_true, packed, right_pair, treeDepth_value,
      treeMember_value, siblingAt]
    cases l.key x <;> by_cases hj : j = l.depth <;>
      simp only [hj, reduceCtorEq, Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
        ite_true, ite_false, treeResolve_value]

end TreeStack

def treeSibling (x j : Nat) (t : Word) := scan (siblingOp x j) t.length t

def treeSiblings (h x : Nat) (t : Word) := tab h fun j ↦ treeSibling x j t

theorem treeSibling_value (W : Wire P) (z : Nat) (x : User M) (j : Nat)
    (t : Tree (User M) (P z)) :
    treeSibling x.val j (treeCode W z t) = keys W z (siblingAt t x j).resolve :=
  (sibling_law W z x j).value t trivial _ fun u _ h ↦ (sibling_length W z x j u).trans h

theorem treeSiblings_value (W : Wire P) (z h : Nat) (x : User M) (t : Tree (User M) (P z)) :
    treeSiblings h x.val (treeCode W z t) = siblingsCode W z h x t :=
  tab_eq fun j ↦ treeSibling_value W z x j.val t

@[fun_prop] theorem treeSibling_time {j : A → Nat} (hx : ComputableInPolyTime x enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeSibling (x a) (j a) (t a)) enc encBits := by
  apply scan_time (f := fun a ↦ siblingOp (x a) (j a)) (length_bits_comp ht) ht
  intro B i g v l r hg hv hl hr
  have member := treeMember_time (hx.comp hg) (left_time hl)
  have here := treeResolve_time (member.ite (left_time hr) (left_time hl))
  have next := member.ite (right_time hl) (right_time hr)
  have atJ := (hj.comp hg).decide_eq' (treeDepth_time (left_time hl))
  exact ((left_time hv).decide_eq' (.const (encUnary 3))).ite_decide
    (atJ.ite_decide here next) (.const [])

@[fun_prop] theorem treeSiblings_time {h : A → Nat} (hh : ComputableInPolyTime h enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeSiblings (h a) (x a) (t a)) enc encBits := by
  have par := ComputableInPolyTime.fst enc encUnary
  exact tab_time hh (treeSibling_time (hx.comp par) (ComputableInPolyTime.snd enc encUnary)
    (ht.comp par))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
