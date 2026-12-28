module

public import Proofs.BeeKEM.PPT.Frontier.RecordTags

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels TreeStack

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

def keyTag (M Q h j d : Nat) : Word :=
  unaryWord (if d < h then focusId M Q h j d else 0)

def spareTag (M h j d : Nat) : Word :=
  unaryWord (if d < h then spareId M h j d else 0)

def emptyBoxes (ps : Word) : Word :=
  encList encBits ((list ps).map fun pk ↦ pair pk [])

def extendTags (M Q h j d e : Nat) (ps tail : Word) : Word :=
  let boxes := emptyBoxes (targetList (spareTag M h j d) ps)
  one (pair (keyTag M Q h j (d+1)) (pair (keyTag M Q h j e) boxes)) ++ tail

theorem keyTag_value (j : Wide.Slot Q) (d : Nat) :
    keyTag M Q h j.val d =
      (wire M Q h).pk 0 ((HeaderLog.strip symbol j).key d) := by
  simp only [keyTag, HeaderLog.strip]
  by_cases ok : d < h
  · rw [ite_eq_left ok, dite_eq_left ok, symbol_value, focus_id]
  · rw [ite_eq_right ok, dite_eq_right ok, symbol_value, init_id]
    rfl

theorem spareTag_value (j : Wide.Slot Q) (d : Nat) :
    spareTag M h j.val d =
      (wire M Q h).pk 0 ((HeaderLog.strip symbol j).dummy (d+1)) := by
  simp only [spareTag, HeaderLog.strip, Nat.add_sub_cancel]
  by_cases ok : d < h
  · rw [ite_eq_left ok, dite_eq_left ok, symbol_value, spare_id]
  · rw [ite_eq_right ok, dite_eq_right ok, symbol_value, init_id]
    rfl

noncomputable def pathTags (j : Wide.Slot Q) (u : User M)
    (t : Tree (User M) (Scheme M Q h)) :=
  versions (wire M Q h) 0 ((t.plan (Header.keys _) u (HeaderLog.strip symbol j)).path.layers)

private theorem extend_value (j : Wide.Slot Q) (u : User M)
    (t : Tree (User M) (Scheme M Q h)) (d : Nat) (ps : List (Tags M Q h)) :
    let a := (t.plan (Header.keys _) u (HeaderLog.strip symbol j)).extend
      (Header.keys _) (HeaderLog.strip symbol j) (d+1) ps
    extendTags M Q h j.val d t.depth (keys (wire M Q h) 0 ps) (pathTags j u t) =
      versions (wire M Q h) 0 a.path.layers := by
  dsimp only
  rw [extendTags, keyTag_value j, keyTag_value j, spareTag_value j, keys,
    targetList_value (wire M Q h) 0 _ ps]
  simp only [emptyBoxes, bits_list, pathTags, versions, Plan.extend, Tree.plan_top, List.map_cons,
    versionCode, Version.wrap, List.map_map, Function.comp_def, one,
    encList_cons, encList_nil, List.append_nil]
  rfl

theorem pathTags_node (j : Wide.Slot Q) (u : User M)
    (l r : Tree (User M) (Scheme M Q h)) (vs : List (Version (Scheme M Q h))) :
    pathTags j u (.node l r vs) =
      if l.key u = none then
        extendTags M Q h j.val l.depth r.depth (keys (wire M Q h) 0 l.resolve) (pathTags j u r)
      else
        extendTags M Q h j.val l.depth l.depth (keys (wire M Q h) 0 r.resolve) (pathTags j u l) := by
  rw [pathTags, Tree.plan]
  split
  · exact (extend_value j u r l.depth l.resolve).symm
  · exact (extend_value j u l l.depth r.resolve).symm

section Time

variable {M Q h j d e : A → Nat} {ps tail : A → Word}

@[fun_prop] theorem keyTag_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x ↦ keyTag (M x) (Q x) (h x) (j x) (d x)) enc encBits :=
  unaryWord_time ((unary_lt' hd hh).ite_decide (focusId_time hm hq hh hj hd) (.const 0))

@[fun_prop] theorem spareTag_time (hm : ComputableInPolyTime M enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x ↦ spareTag (M x) (h x) (j x) (d x)) enc encBits :=
  unaryWord_time ((unary_lt' hd hh).ite_decide (spareId_time hm hh hj hd) (.const 0))

@[fun_prop] theorem emptyBoxes_time (hp : ComputableInPolyTime ps enc encBits) :
    ComputableInPolyTime (fun x ↦ emptyBoxes (ps x)) enc encBits := by
  have boxes := pair_time (ComputableInPolyTime.snd enc encBits) (.const [])
  have targets := (Decoder.list Decoder.bits).computableInPolyTime.comp hp
  exact (mapWith boxes id' targets).of_enc_eq fun _ ↦ rfl

@[fun_prop] theorem extendTags_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (he : ComputableInPolyTime e enc encUnary) (hp : ComputableInPolyTime ps enc encBits)
    (ht : ComputableInPolyTime tail enc encBits) :
    ComputableInPolyTime (fun x ↦
      extendTags (M x) (Q x) (h x) (j x) (d x) (e x) (ps x) (tail x)) enc encBits := by
  have boxes := emptyBoxes_time (targetList_time (spareTag_time hm hh hj hd) hp)
  have top := keyTag_time hm hq hh hj (unary_add' hd (.const 1))
  have child := keyTag_time hm hq hh hj he
  exact bitsAppend (one_time (pair_time top (pair_time child boxes))) ht

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records
