module

public import Proofs.BeeKEM.PPT.Frontier.RecordSendLayer

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels TreeStack

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

def scale (M Q h : Nat) := 20 * Wide.count M Q h + 11

private theorem key_size (a : Tags M Q h) :
    ((wire M Q h).pk 0 a).length ≤ Wide.count M Q h := by
  change (unaryWord (num M Q h a).val).length ≤ _
  rw [unaryWord_length]
  exact (num M Q h a).isLt.le

private theorem emptyBoxes_size (ps : List Word) :
    (emptyBoxes (encList encBits ps)).length ≤ 3 * (encList encBits ps).length := by
  rw [emptyBoxes, bits_list]
  induction ps with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [List.map_cons, encList_cons, List.length_append, length_delimit,
      encBits_apply, size_pair, List.length_nil]
    omega

private theorem targets_size (spare : Word) (ps : List Word) :
    (emptyBoxes (targetList spare (encList encBits ps))).length ≤
      3 * ((2 * spare.length + 1) + (encList encBits ps).length) := by
  rw [targetList]
  split
  · refine (emptyBoxes_size [spare]).trans ?_
    change 3 * (one spare).length ≤ _
    rw [size_one]
    omega
  · exact (emptyBoxes_size ps).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

private theorem extend_size (j : Wide.Slot Q) (d e : Nat) (ps : List (Tags M Q h)) (tail : Word) :
    (extendTags M Q h j.val d e (keys (wire M Q h) 0 ps) tail).length ≤
      scale M Q h + 6 * (keys (wire M Q h) 0 ps).length + tail.length := by
  rw [extendTags, List.length_append, size_one, size_pair, size_pair]
  have top : (keyTag M Q h j.val (d+1)).length ≤ Wide.count M Q h := by
    rw [keyTag_value j]
    exact key_size _
  have child : (keyTag M Q h j.val e).length ≤ Wide.count M Q h := by
    rw [keyTag_value j]
    exact key_size _
  have fallback : (spareTag M h j.val d).length ≤ Wide.count M Q h := by
    rw [spareTag_value j]
    exact key_size _
  have boxes := targets_size (spareTag M h j.val d) (ps.map ((wire M Q h).pk 0))
  unfold scale keys
  omega

theorem pathTags_size (j : Wide.Slot Q) (u : User M) (t : Tree (User M) (Scheme M Q h)) :
    (pathTags j u t).length ≤ scale M Q h * (treeCode (wire M Q h) 0 t).length := by
  induction t with
  | empty | tomb | leaf => exact Nat.zero_le _
  | node l r vs il ir =>
    have resolve (a : Tree (User M) (Scheme M Q h)) :
        6 * (keys (wire M Q h) 0 a.resolve).length ≤
          scale M Q h * (treeCode (wire M Q h) 0 a).length :=
      Nat.mul_le_mul (by unfold scale; omega) (resolve_length (wire M Q h) 0 a)
    have room : scale M Q h ≤ scale M Q h * (2 * (versions (wire M Q h) 0 vs).length + 15) :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [pathTags_node, code_node_length, Nat.mul_add, Nat.mul_add]
    split
    · refine (extend_size j _ _ _ _).trans ?_
      have := resolve l
      omega
    · refine (extend_size j _ _ _ _).trans ?_
      have := resolve r
      omega

@[fun_prop] theorem scale_time {M Q h : A → Nat} (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun x ↦ scale (M x) (Q x) (h x)) enc encUnary := by
  have width := unary_mul' (unary_add' hq (.const 1)) hh
  have count := unary_add' (unary_add' hm (.const 1)) (unary_add' width width)
  exact unary_add' (unary_mul' (.const 20) count) (.const 11)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records
