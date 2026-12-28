module

public import Proofs.BeeKEM.PPT.Frontier.TreeBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

namespace TreeStack

theorem reorder_shrinks (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) (xs : List (User M)) :
    (treeCode W z (Batch.reorder t xs)).length ≤ (treeCode W z t).length ∧
      (Batch.reorder t xs).depth = t.depth := by
  induction xs generalizing t with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons x xs ih =>
    have next := ih (Batch.reinsert t x)
    refine ⟨next.1.trans (reinsert_length W z x t), next.2.trans ?_⟩
    unfold Batch.reinsert
    split
    · rfl
    · rw [Tree.depth_splice]

theorem reblank_shrinks (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) (xs : List (User M)) :
    (treeCode W z (Batch.reblank t xs)).length ≤ (treeCode W z t).length ∧
      (Batch.reblank t xs).depth = t.depth := by
  induction xs generalizing t with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons x xs ih =>
    have next := ih (t.removeMember x)
    exact ⟨next.1.trans (remove_length W z x t), next.2.trans (Tree.depth_remove _ _)⟩

theorem depth_finish_le {V : Suite} (t : Tree (User M) V) : t.depth ≤ (Batch.finish t).depth := by
  match t with
  | .leaf .. => exact Nat.zero_le _
  | .node _ _ [] | .node _ _ [_] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact le_rfl

theorem merge_bound (W : Wire P) {z n : Nat} {t : Tree (User M) (P z)} (ht : Fits t n)
    (ms : List (Message (User M) (P z))) :
    (treeCode W z (Batch.merge t ms)).length + 18 * 2^t.depth ≤
      (treeCode W z t).length + 18 * (one (wordsOf (msgCode W z) ms)).length +
        18 * 2^(Batch.merge t ms).depth := by
  let out := ms.filterMap Message.removed
  let ins := (ms.filterMap Message.added).eraseDups.filter fun x ↦ x ∉ out
  let t₁ := Batch.pass t ms
  let t₂ := Batch.reorder t₁ ins
  let t₃ := Batch.reblank t₂ out
  have h₁ : (treeCode W z t₁).length + 18 * 2^t.depth ≤
      (treeCode W z t).length + 18 * (wordsOf (msgCode W z) ms).length + 18 * 2^t₁.depth :=
    (pass_step W z M).bound ht ms
  have h₂ : (treeCode W z t₂).length ≤ (treeCode W z t₁).length ∧ t₂.depth = t₁.depth :=
    reorder_shrinks W z t₁ ins
  have h₃ : (treeCode W z t₃).length ≤ (treeCode W z t₂).length ∧ t₃.depth = t₂.depth :=
    reblank_shrinks W z t₂ out
  have h₄ : (treeCode W z (Batch.merge t ms)).length ≤ (treeCode W z t₃).length + 18 :=
    finish_length W z t₃
  have depth : t₁.depth ≤ (Batch.merge t ms).depth :=
    (h₃.2.trans h₂.2).ge.trans (depth_finish_le t₃)
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) depth
  rw [size_one]
  omega

def round {V : Suite} (t : Tree (User M) V) : List (Message (User M) V) → Tree (User M) V
  | [m] => m.apply t
  | xs => Batch.merge t xs

def roll (t xs : Word) :=
  if len xs = 1 then treeApply false t (get xs 0) else treeMerge t (list xs)

variable {z n : Nat} {t : Tree (User M) (P z)}

theorem roll_value (W : Wire P) (ht : Fits t n) (xs : List (Message (User M) (P z))) :
    roll (treeCode W z t) (wordsOf (msgCode W z) xs) = treeCode W z (round t xs) := by
  simp only [roll, len, get, wordsOf, bits_list, List.length_map, treeMerge_value W ht]
  match xs with
  | [m] => exact treeApply_value W z t ht.perfect m
  | [] | _ :: _ :: _ => rfl

theorem round_fits (W : Wire P) (ht : Fits t n) (xs : List (Message (User M) (P z))) :
    Fits (round t xs) (n + (one (wordsOf (msgCode W z) xs)).length) := by
  have le : xs.length ≤ (wordsOf (msgCode W z) xs).length := by
    simpa only [List.length_map, wordsOf] using
      length_le_length_encList encBits (xs.map (msgCode W z))
  rw [size_one]
  suffices h : Fits (round t xs) (n + xs.length) from h.mono (by omega)
  match xs with
  | [m] => exact (ht.apply m).mono (by rw [List.length_singleton]; split <;> omega)
  | [] | _ :: _ :: _ => exact (ht.merge _).mono (Nat.add_le_add_left List.countP_le_length _)

theorem round_bound (W : Wire P) (ht : Fits t n) (xs : List (Message (User M) (P z))) :
    (treeCode W z (round t xs)).length + 18 * 2^t.depth ≤
      (treeCode W z t).length + 18 * (one (wordsOf (msgCode W z) xs)).length +
        18 * 2^(round t xs).depth := by
  match xs with
  | [m] =>
    have h := (apply_step W z M).charge ht m
    change (treeCode W z (m.apply t)).length + 18 * 2^t.depth ≤
      (treeCode W z t).length + 18 * (one (one (msgCode W z m))).length + 18 * 2^(m.apply t).depth
    rw [size_one]
    omega
  | [] | _ :: _ :: _ => exact merge_bound W ht _

theorem rounds (W : Wire P) (z M : Nat) :
    Realizes W z (wordsOf (msgCode (M := M) W z)) round roll where
  step h := roll_value W h
  fits h := round_fits W h
  charge h := round_bound W h

theorem roll_time :
    ComputableInPolyTime (fun p : Word × Word ↦ roll p.1 p.2)
      (encProd encBits encBits) encBits := by
  have a := ComputableInPolyTime.fst encBits encBits
  have b := ComputableInPolyTime.snd encBits encBits
  have one := treeApply_time false a (get_time b (.const 0))
  have many := treeMerge_time a ((Decoder.list Decoder.bits).computableInPolyTime.comp b)
  exact ((len_time b).decide_eq' (.const 1)).ite_decide one many

end TreeStack

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
