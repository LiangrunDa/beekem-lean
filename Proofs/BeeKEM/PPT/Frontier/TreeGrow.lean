module

public import Proofs.BeeKEM.PPT.Frontier.TreeRead

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

namespace TreeStack

def vacancyOp (v l r : Word) : Word :=
  if left v = encUnary 3 then join (right l) (right r) [] else one blank

def fillOp (x : Nat) (pk : Word) (v l r : Word) : Word :=
  if left v = encUnary 3 then
    if treeSpace (left r) then join (left l) (right r) []
    else if treeSpace (left l) then join (right l) (left r) []
    else join (left l) (left r) (right v)
  else if left v = encUnary 0 then one (leaf x pk) else one v

theorem vacant_length (W : Wire P) (z M d : Nat) :
    (treeCode W z (Tree.vacant d : Tree (User M) _)).length + 15 = 18 * 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Tree.vacant, code_node_length, pow_succ]
    have hv : (versions W z []).length = 0 := rfl
    omega

theorem vacant_small (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) (hp : t.Perfect) :
    (treeCode W z (Tree.vacant t.depth : Tree (User M) _)).length ≤
      (treeCode W z t).length := by
  induction t with
  | empty => exact le_rfl
  | tomb u => simp only [Tree.depth, Tree.vacant, code_empty_length, code_tomb_length]; omega
  | leaf u p => simp only [Tree.depth, Tree.vacant, code_empty_length, code_leaf_length]; omega
  | node l r vs il ir =>
    have a := il hp.1
    have b := ir hp.2.1
    rw [← hp.2.2] at b
    rw [Tree.depth, Tree.vacant, code_node_length, code_node_length]
    have hv : (versions W z []).length = 0 := rfl
    omega

theorem vacancy_law (W : Wire P) (z M : Nat) :
    Law W z vacancyOp
      (fun t : Tree (User M) _ ↦ treeCode W z (Tree.vacant t.depth : Tree (User M) _))
      Tree.Perfect where
  sub _ _ _ h := ⟨h.1,h.2.1⟩
  empty := rfl
  tomb _ := rfl
  leaf _ _ := rfl
  node l r vs h := by
    simp only [vacancyOp, branch, left_pair, ite_true, packed, right_pair, Tree.depth,
      Tree.vacant, code_node, h.2.2]
    rfl

theorem grow_length (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) :
    (treeCode W z t.grow).length + 18 * 2^t.depth =
      (treeCode W z t).length + 18 * 2^t.grow.depth := by
  unfold Tree.grow
  split
  · rfl
  · rw [code_node_length, Tree.depth, pow_succ]
    have hv : (versions W z []).length = 0 := rfl
    have eq := vacant_length W z M t.depth
    omega

theorem fill_length (W : Wire P) (z : Nat) (x : User M) (p : (P z).PK)
    (t : Tree (User M) (P z)) :
    (treeCode W z (t.fill x p)).length ≤
      (treeCode W z t).length + (one (leaf x.val (W.pk z p))).length := by
  induction t with
  | empty => exact Nat.le_add_left _ _
  | tomb | leaf => exact Nat.le_add_right _ _
  | node l r vs il ir =>
    have hv : (versions W z []).length = 0 := rfl
    rw [Tree.fill]
    split_ifs <;> simp only [code_node_length] <;> omega

theorem fill_law (W : Wire P) (z : Nat) (x : User M) (p : (P z).PK) :
    Law W z (fillOp x.val (W.pk z p))
      (fun t ↦ treeCode W z (t.fill x p)) (fun _ ↦ True) where
  sub _ _ _ _ := ⟨trivial,trivial⟩
  empty := rfl
  tomb _ := rfl
  leaf _ _ := rfl
  node l r vs _ := by
    simp only [fillOp, branch, left_pair, ite_true, packed, right_pair, treeSpace_value]
    rw [Tree.fill]
    split_ifs <;> rw [code_node] <;> rfl

theorem add_length (W : Wire P) (z : Nat) (x : User M) (p : (P z).PK)
    (t : Tree (User M) (P z)) :
    (treeCode W z (t.addMember x p)).length + 18 * 2^t.depth ≤
      (treeCode W z t).length + (one (leaf x.val (W.pk z p))).length +
        18 * 2^(t.addMember x p).depth := by
  have grow := grow_length W z t
  have fill := fill_length W z x p t.grow
  have out := grow_length W z (t.grow.fill x p)
  rw [Tree.depth_fill] at out
  unfold Tree.addMember
  omega

end TreeStack

def treeCreate (x : Nat) (pk : Word) : Word := join (one (leaf x pk)) (one blank) []

def treeVacant (t : Word) := scan vacancyOp t.length t

def treeGrow (t : Word) := if treeSpace t then t else join t (treeVacant t) []

def treeFill (x : Nat) (pk t : Word) :=
  scan (fillOp x pk) (t.length + (one (leaf x pk)).length) t

def treeAdd (x : Nat) (pk t : Word) := treeGrow (treeFill x pk (treeGrow t))

theorem treeCreate_value (W : Wire P) (z : Nat) (x : User M) (p : (P z).PK) :
    treeCreate x.val (W.pk z p) = treeCode W z (Tree.createGroup x p) := by
  rw [Tree.createGroup, code_node]
  rfl

theorem treeVacant_value (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) (hp : t.Perfect) :
    treeVacant (treeCode W z t) = treeCode W z (Tree.vacant t.depth : Tree (User M) _) :=
  (vacancy_law W z M).value t hp _ fun u hu h ↦ (vacant_small W z u hu).trans h

theorem treeGrow_value (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) (hp : t.Perfect) :
    treeGrow (treeCode W z t) = treeCode W z t.grow := by
  rw [treeGrow, treeSpace_value, treeVacant_value W z t hp, Tree.grow]
  split
  · rfl
  · rw [code_node]
    rfl

theorem treeFill_value (W : Wire P) (z : Nat) (x : User M) (p : (P z).PK)
    (t : Tree (User M) (P z)) :
    treeFill x.val (W.pk z p) (treeCode W z t) = treeCode W z (t.fill x p) :=
  (fill_law W z x p).value t trivial _ fun u _ h ↦
    (fill_length W z x p u).trans (Nat.add_le_add_right h _)

theorem treeAdd_value (W : Wire P) (z : Nat) (x : User M) (p : (P z).PK)
    (t : Tree (User M) (P z)) (hp : t.Perfect) :
    treeAdd x.val (W.pk z p) (treeCode W z t) = treeCode W z (t.addMember x p) := by
  rw [treeAdd, treeGrow_value W z t hp, treeFill_value,
    treeGrow_value W z _ (Tree.perfect_fill (Tree.perfect_grow hp) _ _)]
  rfl

variable {t pk : A → Word} {x : A → Nat}

@[fun_prop] theorem treeCreate_time (hx : ComputableInPolyTime x enc encUnary)
    (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a ↦ treeCreate (x a) (pk a)) enc encBits :=
  join_time (one_time (leaf_time hx hpk)) (.const _) (.const _)

@[fun_prop] theorem treeVacant_time (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeVacant (t a)) enc encBits := by
  apply scan_time (f := fun _ ↦ vacancyOp) (length_bits_comp ht) ht
  intro B i g v l r _ hv hl hr
  exact ((left_time hv).decide_eq' (.const (encUnary 3))).ite_decide
    (join_time (right_time hl) (right_time hr) (.const [])) (.const (one blank))

@[fun_prop] theorem treeGrow_time (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeGrow (t a)) enc encBits :=
  (treeSpace_time ht).ite ht (join_time ht (treeVacant_time ht) (.const []))

@[fun_prop] theorem treeFill_time (hx : ComputableInPolyTime x enc encUnary)
    (hpk : ComputableInPolyTime pk enc encBits) (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeFill (x a) (pk a) (t a)) enc encBits := by
  have fresh := one_time (leaf_time hx hpk)
  have bound := unary_add' (length_bits_comp ht) (length_bits_comp fresh)
  apply scan_time (f := fun a ↦ fillOp (x a) (pk a)) bound ht
  intro B i g v l r hg hv hl hr
  have tag := left_time hv
  have l₀ := left_time hl
  have r₀ := left_time hr
  have left := join_time (right_time hl) r₀ (.const [])
  have right := join_time l₀ (right_time hr) (.const [])
  have stay := join_time l₀ r₀ (right_time hv)
  have add := (treeSpace_time r₀).ite right ((treeSpace_time l₀).ite left stay)
  exact (tag.decide_eq' (.const (encUnary 3))).ite_decide add
    ((tag.decide_eq' (.const (encUnary 0))).ite_decide (fresh.comp hg) (one_time hv))

@[fun_prop] theorem treeAdd_time (hx : ComputableInPolyTime x enc encUnary)
    (hpk : ComputableInPolyTime pk enc encBits) (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ treeAdd (x a) (pk a) (t a)) enc encBits :=
  treeGrow_time (treeFill_time hx hpk (treeGrow_time ht))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
