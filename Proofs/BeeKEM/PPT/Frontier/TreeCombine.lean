module

public import Proofs.BeeKEM.PPT.Frontier.TreeInstall

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

namespace TreeStack

def hasWord (xs a : Word) : Bool := (list xs).any fun b ↦ decide (a = b)

def recipients (v : Word) : Word :=
  one (left (right v)) ++ encList encBits ((list (right (right v))).map left)

def covered (xs v : Word) : Bool := (list xs).all fun a ↦ hasWord (recipients v) a

def keepOld (vs retired : Word) : Word :=
  encList encBits ((list vs).filter fun w ↦ !hasWord retired (left w))

def chooseFresh (p : Word) (j : Nat) : Word :=
  encList encBits ((((list (right p)).reverse).drop j).take 1)

def combine (l r old retired fresh : Word) : Word :=
  if len fresh = 0 then join l r []
  else
    let kept := keepOld old retired
    if len kept = 0 then
      if covered (treeResolve l ++ treeResolve r) (get fresh 0) then join l r fresh
      else join l r []
    else join l r (fresh ++ kept)

theorem versions_len (W : Wire P) (z : Nat) (vs : List (Version (P z))) :
    len (versions W z vs) = vs.length := by
  rw [len, versions, bits_list, List.length_map]

theorem hasWord_value (W : Wire P) (z : Nat) (ps : List (P z).PK) (p : (P z).PK) :
    hasWord (keys W z ps) (W.pk z p) = decide (p ∈ ps) := by
  rw [hasWord, keys, bits_list, Bool.eq_iff_iff]
  simp [List.any_eq_true, (W.pk z).injective.eq_iff]

theorem recipients_value (W : Wire P) (z : Nat) (v : Version (P z)) :
    recipients (versionCode W z v) = keys W z v.recipients := by
  simp only [recipients, versionCode, left_pair, right_pair, bits_list, List.map_map,
    Function.comp_def, Version.recipients, keys, List.map_cons, encList_cons, one,
    encList_nil, List.append_nil]

theorem covered_value (W : Wire P) (z : Nat) (ps : List (P z).PK) (v : Version (P z)) :
    covered (keys W z ps) (versionCode W z v) = ps.all (fun p ↦ p ∈ v.recipients) := by
  rw [covered, recipients_value]
  have dec : list (keys W z ps) = ps.map (W.pk z) := bits_list _
  rw [dec, List.all_map]
  simp only [Function.comp_def, hasWord_value]

theorem keepOld_value (W : Wire P) (z : Nat) (vs : List (Version (P z)))
    (retired : List (P z).PK) :
    keepOld (versions W z vs) (keys W z retired) =
      versions W z (vs.filter (fun v ↦ v.pk ∉ retired)) := by
  have eq (v : Version (P z)) :
      (!hasWord (keys W z retired) (left (versionCode W z v))) = decide (v.pk ∉ retired) := by
    rw [versionCode, left_pair, hasWord_value]
    simp
  simp only [keepOld, versions, bits_list, List.filter_map, Function.comp_def, eq]

theorem chooseFresh_value (W : Wire P) (z : Nat) (p : Patch (P z)) (j : Nat) :
    chooseFresh (patchCode W z p) j = versions W z p.layers.reverse[j]?.toList := by
  simp only [chooseFresh, patchCode, right_pair, bits_list, versions, ← List.map_reverse,
    ← List.map_drop, ← List.map_take, List.take_one, List.head?_drop]

theorem combine_value (W : Wire P) (z : Nat) (l r : Tree (User M) (P z))
    (old : List (Version (P z))) (ds : List (P z).PK) (v : Option (Version (P z))) :
    combine (treeCode W z l) (treeCode W z r) (versions W z old) (keys W z ds)
      (versions W z v.toList) = treeCode W z (Tree.mergeNode l r old ds v) := by
  simp only [combine, versions_len, keepOld_value, treeResolve_value, ← keys_append]
  cases v with
  | none =>
    rw [Tree.mergeNode, code_node]
    rfl
  | some v =>
    have hv : get (versions W z [v]) 0 = versionCode W z v := by
      rw [get, versions, bits_list]
      rfl
    simp only [hv, covered_value, Tree.mergeNode, Option.toList_some, List.length_singleton,
      Nat.one_ne_zero, ite_false]
    cases old.filter (fun w ↦ w.pk ∉ ds) with
    | nil =>
      simp only [List.length_nil, ite_true]
      split <;> rw [code_node]
      rfl
    | cons u us =>
      simp only [List.length_cons, Nat.succ_ne_zero, ite_false, ← versions_append]
      rw [code_node]
      rfl

theorem versions_cons (W : Wire P) (z : Nat) (v : Version (P z)) (vs : List (Version (P z))) :
    (versions W z (v :: vs)).length =
      2 * (versionCode W z v).length + 1 + (versions W z vs).length := by
  simp only [versions, List.map_cons, encList_cons, List.length_append, length_delimit,
    encBits_apply]

theorem merge_length (W : Wire P) (z : Nat) (l r : Tree (User M) (P z))
    (old : List (Version (P z))) (ds : List (P z).PK) (v : Option (Version (P z))) :
    (treeCode W z (Tree.mergeNode l r old ds v)).length ≤
      (treeCode W z (.node l r old)).length + 2 * (versions W z v.toList).length := by
  have nil : (versions W z []).length = 0 := rfl
  have keep : (versions W z (old.filter (fun w ↦ w.pk ∉ ds))).length ≤
      (versions W z old).length :=
    length_encList_sublist encBits ((List.filter_sublist).map (versionCode W z))
  cases v with
  | none =>
    rw [Tree.mergeNode, code_node_length, code_node_length]
    omega
  | some v =>
    rw [Tree.mergeNode]
    cases h : old.filter (fun w ↦ w.pk ∉ ds) with
    | nil =>
      simp only [Option.toList_some]
      split <;> rw [code_node_length, code_node_length] <;> omega
    | cons w ws =>
      rw [h] at keep
      rw [code_node_length, code_node_length, Option.toList_some, versions_cons W z v,
        versions_cons W z v]
      omega

variable {v xs a vs ds p l r old f : A → Word} {j : A → Nat}

theorem hasWord_time (hxs : ComputableInPolyTime xs enc encBits)
    (ha : ComputableInPolyTime a enc encBits) :
    ComputableInPolyTime (fun t ↦ hasWord (xs t) (a t)) enc encBool :=
  anyWith ((ComputableInPolyTime.fst encBits encBits).decide_eq'
    (ComputableInPolyTime.snd encBits encBits)) ha
    ((Decoder.list Decoder.bits).computableInPolyTime.comp hxs)

theorem recipients_time (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun t ↦ recipients (v t)) enc encBits := by
  have focus := one_time (left_time (right_time hv))
  have boxes := (Decoder.list Decoder.bits).computableInPolyTime.comp (right_time (right_time hv))
  have names := mapWith (left_time (ComputableInPolyTime.snd enc encBits)) id' boxes
  exact bitsAppend focus (names.of_enc_eq fun _ ↦ rfl)

theorem covered_time (hxs : ComputableInPolyTime xs enc encBits)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun t ↦ covered (xs t) (v t)) enc encBool :=
  allWith (hasWord_time (ComputableInPolyTime.fst encBits encBits)
    (ComputableInPolyTime.snd encBits encBits)) (recipients_time hv)
    ((Decoder.list Decoder.bits).computableInPolyTime.comp hxs)

theorem keepOld_time (hvs : ComputableInPolyTime vs enc encBits)
    (hds : ComputableInPolyTime ds enc encBits) :
    ComputableInPolyTime (fun t ↦ keepOld (vs t) (ds t)) enc encBits := by
  have mem := hasWord_time (ComputableInPolyTime.fst encBits encBits)
    (left_time (ComputableInPolyTime.snd encBits encBits))
  have input := (Decoder.list Decoder.bits).computableInPolyTime.comp hvs
  exact (filterWith (bool_not.comp mem) hds input).of_enc_eq fun _ ↦ rfl

theorem chooseFresh_time (hp : ComputableInPolyTime p enc encBits)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun t ↦ chooseFresh (p t) (j t)) enc encBits := by
  have vs := (Decoder.list Decoder.bits).computableInPolyTime.comp (right_time hp)
  have drop := listDropWithInput ((listReverse encBits).comp vs) hj
  exact (listTakeWithInput drop (.const 1)).of_enc_eq fun _ ↦ rfl

theorem combine_time (hl : ComputableInPolyTime l enc encBits)
    (hr : ComputableInPolyTime r enc encBits) (hold : ComputableInPolyTime old enc encBits)
    (hds : ComputableInPolyTime ds enc encBits) (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun t ↦ combine (l t) (r t) (old t) (ds t) (f t)) enc encBits := by
  have kept := keepOld_time hold hds
  have multi := join_time hl hr (bitsAppend hf kept)
  have peers := bitsAppend (treeResolve_time hl) (treeResolve_time hr)
  have enough := covered_time peers (get_time hf (.const 0))
  have bare := join_time hl hr (.const [])
  have single := enough.ite (join_time hl hr hf) bare
  have merge := ((len_time kept).decide_eq' (.const 0)).ite_decide single multi
  exact ((len_time hf).decide_eq' (.const 0)).ite_decide bare merge

end TreeStack

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
