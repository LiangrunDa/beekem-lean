module

public import Proofs.BeeKEM.PPT.Frontier.TreeLoop
public import Proofs.BeeKEM.PPT.Frontier.TreeSplice
public import Proofs.BeeKEM.PPT.Frontier.TreeRemove
public import Proofs.BeeKEM.PPT.Frontier.History

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

def treeApply (many : Bool) (t m : Word) : Word :=
  let tag := left m
  let x := (left (right m)).length
  let p := right (right m)
  if tag = encUnary 0 then
    if many && treeMember x t then t else treeAdd x p t
  else if tag = encUnary 1 then treeRemove x t
  else if many then treeSplice x (left p) (right p) t else treeInstall x (left p) t

theorem treeApply_value (W : Wire P) (z : Nat) (t : Tree (User M) (P z))
    (hp : t.Perfect) (m : Message (User M) (P z)) :
    treeApply false (treeCode W z t) (msgCode W z m) = treeCode W z (m.apply t) := by
  cases m with
  | add x p =>
    simp only [treeApply, msgCode, addMsg, left_pair, right_pair, size_unary, ite_true,
      Bool.false_and, Bool.false_eq_true, ite_false]
    exact treeAdd_value W z x p t hp
  | remove x ds =>
    simp only [treeApply, msgCode, removeMsg, left_pair, right_pair, size_unary, ite_true,
      encUnary.injective.eq_iff, Nat.one_ne_zero, ite_false]
    exact treeRemove_value W z x t
  | update x p ds =>
    simp only [treeApply, msgCode, updateMsg, left_pair, right_pair, size_unary,
      encUnary.injective.eq_iff, OfNat.ofNat_ne_zero, show (2:Nat) ≠ 1 by decide,
      Bool.false_eq_true, ite_false]
    exact treeInstall_value W z x p t hp

theorem treeApplyOne_value (W : Wire P) (z : Nat) (t : Tree (User M) (P z))
    (hp : t.Perfect) (m : Message (User M) (P z)) :
    treeApply true (treeCode W z t) (msgCode W z m) = treeCode W z (Batch.applyOne t m) := by
  cases m with
  | add x p =>
    simp only [treeApply, msgCode, addMsg, left_pair, right_pair, size_unary, ite_true,
      Bool.true_and, treeMember_value, treeAdd_value W z x p t hp, Batch.applyOne]
    cases t.key x <;> rfl
  | remove x ds =>
    simp only [treeApply, msgCode, removeMsg, left_pair, right_pair, size_unary, ite_true,
      encUnary.injective.eq_iff, Nat.one_ne_zero, ite_false]
    exact treeRemove_value W z x t
  | update x p ds =>
    simp only [treeApply, msgCode, updateMsg, left_pair, right_pair, size_unary,
      encUnary.injective.eq_iff, OfNat.ofNat_ne_zero, show (2:Nat) ≠ 1 by decide,
      ite_true, ite_false]
    exact treeSplice_value W z x p ds t hp

@[fun_prop] theorem treeApply_time (many : Bool) {t m : A → Word}
    (ht : ComputableInPolyTime t enc encBits) (hm : ComputableInPolyTime m enc encBits) :
    ComputableInPolyTime (fun a ↦ treeApply many (t a) (m a)) enc encBits := by
  have tag := left_time hm
  have x := length_bits_comp (left_time (right_time hm))
  have p := right_time (right_time hm)
  have path := left_time p
  have multi := ComputableInPolyTime.const (encIn := enc) (encOut := encBool) many
  have add := (bool_and' multi (treeMember_time x ht)).ite ht (treeAdd_time x p ht)
  have edit := multi.ite (treeSplice_time x path (right_time p) ht) (treeInstall_time x path ht)
  have rest := (tag.decide_eq' (.const (encUnary 1))).ite_decide (treeRemove_time x ht) edit
  exact (tag.decide_eq' (.const (encUnary 0))).ite_decide add rest

namespace TreeStack

theorem size_added (x : Nat) (pk : Word) :
    (one (leaf x pk)).length ≤ 18 * (one (addMsg x pk)).length := by
  simp only [leaf, addMsg, size_one, size_pair, size_unary]
  omega

theorem size_updated (x : Nat) (p old : Word) :
    2 * p.length ≤ 18 * (one (updateMsg x p old)).length := by
  simp only [updateMsg, size_one, size_pair, size_unary]
  omega

theorem apply_step (W : Wire P) (z M : Nat) :
    Realizes W z (msgCode (M := M) W z) (fun t m ↦ m.apply t) (treeApply false) where
  step h m := treeApply_value W z _ h.perfect m
  fits h m := (h.apply m).mono (by rw [size_one]; split <;> omega)
  charge := by
    intro t n h m
    cases m with
    | add x p =>
      rw [Message.apply, msgCode]
      have ha := add_length W z x p t
      have hc := size_added x.val (W.pk z p)
      omega
    | remove x ds =>
      rw [Message.apply, Tree.depth_remove]
      have h := remove_length W z x t
      omega
    | update x p ds =>
      rw [Message.apply, Tree.depth_install, msgCode]
      have a := install_length W z x p t
      have b := size_updated x.val (patchCode W z p) (encList encBits (ds.map (W.pk z)))
      omega

theorem pass_step (W : Wire P) (z M : Nat) :
    Realizes W z (msgCode (M := M) W z) Batch.applyOne (treeApply true) where
  step h m := treeApplyOne_value W z _ h.perfect m
  fits h m := (h.one m).mono (by rw [size_one]; split <;> omega)
  charge := by
    intro t n h m
    cases m with
    | add x p =>
      rw [Batch.applyOne]
      split
      · exact (apply_step W z M).charge h (.add x p)
      · omega
    | remove x ds => exact (apply_step W z M).charge h (.remove x ds)
    | update x p ds =>
      rw [Batch.applyOne, Tree.depth_splice, msgCode]
      have a := splice_length W z x p ds t h.perfect
      have b := size_updated x.val (patchCode W z p) (encList encBits (ds.map (W.pk z)))
      omega

theorem reinsert_step (W : Wire P) (z M : Nat) :
    Realizes W z (fun x : User M ↦ encUnary x.val) Batch.reinsert
      (fun t u ↦ treeReinsert u.length t) where
  step h x := by rw [size_unary]; exact treeReinsert_value W z x _ h.perfect
  fits h x := (h.reorder [x]).mono (Nat.le_add_right _ _)
  charge := by
    intro t n h x
    have le := reinsert_length W z x t
    have eq : (Batch.reinsert t x).depth = t.depth := by
      unfold Batch.reinsert
      split
      · rfl
      · rw [Tree.depth_splice]
    rw [eq]
    omega

theorem reblank_step (W : Wire P) (z M : Nat) :
    Realizes W z (fun x : User M ↦ encUnary x.val) (fun t x ↦ t.removeMember x)
      (fun t u ↦ treeRemove u.length t) where
  step _ x := by rw [size_unary]; exact treeRemove_value W z x _
  fits h x := (h.remove x).mono (Nat.le_add_right _ _)
  charge := by
    intro t n h x
    have le := remove_length W z x t
    rw [Tree.depth_remove]
    omega

end TreeStack

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
