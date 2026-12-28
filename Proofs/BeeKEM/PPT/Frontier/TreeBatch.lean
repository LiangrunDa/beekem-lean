module

public import Proofs.BeeKEM.PPT.Frontier.TreeMessage
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

namespace TreeStack

def uid (x : User M) : Word := encUnary x.val

def usersOf (tag : Nat) (ms : List Word) : List Word :=
  (ms.filter fun m ↦ decide (left m = encUnary tag)).map fun m ↦ left (right m)

def firstOnly (xs : List Word) : List Word := xs.eraseDupsBy fun a b ↦ decide (a = b)

def joiners (ms : List Word) : List Word :=
  let out := usersOf 1 ms
  (firstOnly (usersOf 0 ms)).filter fun x ↦ !hasWord (encList encBits out) x

theorem additions_value (W : Wire P) (z : Nat) (ms : List (Message (User M) (P z))) :
    usersOf 0 (ms.map (msgCode W z)) = (ms.filterMap Message.added).map uid := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold usersOf at *
    simp only [encUnary_apply, List.replicate_zero] at ih
    cases m <;> simp [List.filterMap_cons, msgCode, addMsg, removeMsg, updateMsg,
      left_pair, right_pair, Message.added, uid, ih]

theorem removals_value (W : Wire P) (z : Nat) (ms : List (Message (User M) (P z))) :
    usersOf 1 (ms.map (msgCode W z)) = (ms.filterMap Message.removed).map uid := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold usersOf at *
    simp [encUnary_apply] at ih
    cases m <;> simp [List.filterMap_cons, msgCode, addMsg, removeMsg, updateMsg,
      left_pair, right_pair, Message.removed, uid, ih]

theorem uid_eq (x y : User M) : uid x = uid y ↔ x = y :=
  encUnary.injective.eq_iff.trans Fin.val_inj

theorem firstOnly_value (xs : List (User M)) :
    firstOnly (xs.map uid) = xs.eraseDups.map uid := by
  match xs with
  | [] => rfl
  | x :: xs =>
    have eq : (fun b : Word ↦ decide (decide (b = uid x) = false)) ∘ uid =
        fun b : User M ↦ !(b == x) := by
      funext b
      simp [uid_eq, Bool.beq_eq_decide_eq]
    rw [firstOnly, List.map_cons, List.eraseDupsBy_cons, List.filter_map, eq, List.eraseDups_cons,
      List.map_cons]
    exact congrArg (List.cons _) (firstOnly_value _)
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem exclude_value (xs : List (User M)) (u : User M) :
    (!hasWord (encList encBits (xs.map uid)) (uid u)) = decide (u ∉ xs) := by
  have h : hasWord (encList encBits (xs.map uid)) (uid u) = decide (u ∈ xs) := by
    rw [hasWord, bits_list, Bool.eq_iff_iff]
    simp [List.any_eq_true, uid_eq]
  rw [h]
  simp

theorem joiners_value (W : Wire P) (z : Nat) (ms : List (Message (User M) (P z))) :
    joiners (ms.map (msgCode W z)) =
      ((ms.filterMap Message.added).eraseDups.filter fun x ↦
        x ∉ ms.filterMap Message.removed).map uid := by
  simp only [joiners, removals_value, additions_value, firstOnly_value, List.filter_map,
    Function.comp_def, exclude_value]

variable {xs : A → List Word}

theorem usersOf_time (tag : Nat) (h : ComputableInPolyTime xs enc (encList encBits)) :
    ComputableInPolyTime (fun a ↦ usersOf tag (xs a)) enc (encList encBits) := by
  have msg := ComputableInPolyTime.snd enc encBits
  have use := (left_time msg).decide_eq' (.const (encUnary tag))
  exact mapWith (left_time (right_time msg)) id' (filterWith use id' h)

theorem firstOnly_time (h : ComputableInPolyTime xs enc (encList encBits)) :
    ComputableInPolyTime (fun a ↦ firstOnly (xs a)) enc (encList encBits) := by
  have a := (ComputableInPolyTime.fst (encProd enc encBits) encBits).snd'
  have b := ComputableInPolyTime.snd (encProd enc encBits) encBits
  exact eraseDupsByWithInput (r := fun _ a b ↦ decide (a = b)) h (a.decide_eq' b)

theorem joiners_time (h : ComputableInPolyTime xs enc (encList encBits)) :
    ComputableInPolyTime (fun a ↦ joiners (xs a)) enc (encList encBits) := by
  have out : ComputableInPolyTime (fun a ↦ encList encBits (usersOf 1 (xs a))) enc encBits :=
    (usersOf_time 1 h).of_enc_eq fun _ ↦ rfl
  have mem := hasWord_time (ComputableInPolyTime.fst encBits encBits)
    (ComputableInPolyTime.snd encBits encBits)
  exact filterWith (bool_not.comp mem) out (firstOnly_time (usersOf_time 0 h))

end TreeStack

def treePass (t : Word) (ms : List Word) := loop (treeApply true) t ms

def treeReorder (t : Word) (xs : List Word) :=
  loop (fun a u ↦ treeReinsert u.length a) t xs

def treeReblank (t : Word) (xs : List Word) :=
  loop (fun a u ↦ treeRemove u.length a) t xs

def treeMerge (t : Word) (ms : List Word) :=
  treeFinish (treeReblank (treeReorder (treePass t ms) (joiners ms)) (usersOf 1 ms))

variable {z n : Nat} {t : Tree (User M) (P z)}

theorem treePass_value (W : Wire P) (ht : Fits t n) (ms : List (Message (User M) (P z))) :
    treePass (treeCode W z t) (ms.map (msgCode W z)) = treeCode W z (Batch.pass t ms) :=
  (pass_step W z M).value ht ms

theorem treeReorder_value (W : Wire P) (ht : Fits t n) (xs : List (User M)) :
    treeReorder (treeCode W z t) (xs.map uid) = treeCode W z (Batch.reorder t xs) :=
  (reinsert_step W z M).value ht xs

theorem treeReblank_value (W : Wire P) (ht : Fits t n) (xs : List (User M)) :
    treeReblank (treeCode W z t) (xs.map uid) = treeCode W z (Batch.reblank t xs) :=
  (reblank_step W z M).value ht xs

theorem treeMerge_value (W : Wire P) (ht : Fits t n) (ms : List (Message (User M) (P z))) :
    treeMerge (treeCode W z t) (ms.map (msgCode W z)) = treeCode W z (Batch.merge t ms) := by
  rw [treeMerge, treePass_value W ht, joiners_value, removals_value,
    treeReorder_value W (ht.pass ms), treeReblank_value W ((ht.pass ms).reorder _),
    treeFinish_value]
  rfl

variable {a : A → Word} {xs : A → List Word}

theorem treePass_time (ha : ComputableInPolyTime a enc encBits)
    (hxs : ComputableInPolyTime xs enc (encList encBits)) :
    ComputableInPolyTime (fun u ↦ treePass (a u) (xs u)) enc encBits :=
  loop_time ha hxs (treeApply_time true (ComputableInPolyTime.fst encBits encBits)
    (ComputableInPolyTime.snd encBits encBits))

theorem treeReorder_time (ha : ComputableInPolyTime a enc encBits)
    (hxs : ComputableInPolyTime xs enc (encList encBits)) :
    ComputableInPolyTime (fun u ↦ treeReorder (a u) (xs u)) enc encBits :=
  loop_time ha hxs (treeReinsert_time
    (length_bits_comp (ComputableInPolyTime.snd encBits encBits))
    (ComputableInPolyTime.fst encBits encBits))

theorem treeReblank_time (ha : ComputableInPolyTime a enc encBits)
    (hxs : ComputableInPolyTime xs enc (encList encBits)) :
    ComputableInPolyTime (fun u ↦ treeReblank (a u) (xs u)) enc encBits :=
  loop_time ha hxs (treeRemove_time
    (length_bits_comp (ComputableInPolyTime.snd encBits encBits))
    (ComputableInPolyTime.fst encBits encBits))

@[fun_prop] theorem treeMerge_time (ha : ComputableInPolyTime a enc encBits)
    (hxs : ComputableInPolyTime xs enc (encList encBits)) :
    ComputableInPolyTime (fun u ↦ treeMerge (a u) (xs u)) enc encBits :=
  treeFinish_time (treeReblank_time (treeReorder_time (treePass_time ha hxs)
    (joiners_time hxs)) (usersOf_time 1 hxs))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
