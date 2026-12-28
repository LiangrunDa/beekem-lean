module

public import Proofs.BeeKEM.PPT.Frontier.Project

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select

variable {P : Nat → Suite}

def patchCode (W : Wire P) (z : Nat) (a : Patch (P z)) : Word :=
  pair (W.pk z a.personal) (encList encBits (a.layers.map (versionCode W z)))

def siblingsCode (W : Wire P) (z : Nat) {M : Nat} (h : Nat) (u : User M)
    (t : Tree (User M) (P z)) : Word :=
  arr fun i : Fin h ↦ encList encBits ((siblingAt t u i.val).resolve.map (W.pk z))

def targetList (fallback peers : Word) : Word :=
  if len peers = 0 then tab 1 (fun _ ↦ fallback) else peers

theorem targetList_value (W : Wire P) (z : Nat) (pk : (P z).PK) (ps : List (P z).PK) :
    targetList (W.pk z pk) (encList encBits (ps.map (W.pk z))) =
      encList encBits ((Version.targets (P := P z) pk ps).map (W.pk z)) := by
  have read : list (encList encBits (ps.map (W.pk z))) = ps.map (W.pk z) :=
    (Decoder.list Decoder.bits).decode_enc _
  rw [targetList, len, read, List.length_map]
  cases ps <;> rfl

def makePatch (M Q h : Nat) (a : MaskCode) (j : Nat) (table vs siblings : Word) : Word :=
  let personal := get table (focusId M Q h j 0)
  let layers := (List.range h).map fun i ↦
    let peers := targetList (get table (spareId M h j i)) (get siblings i)
    projectKey M Q h a j table peers (get vs i)
  pair personal (encList encBits layers.reverse)

theorem makePatch_value (W : Wire P) (z : Nat) {M Q h : Nat} (R : Mask M Q) (hh : 0 < h)
    (j : Wide.Slot Q) (T : Wide.Table (P z) M Q h) (vs : Fin h → Version (P z))
    (u : User M) (t : Tree (User M) (P z)) :
    makePatch M Q h (maskBits R) j.val (publicCode W z (Wide.allKeys T)) (pathCode W z vs)
      (siblingsCode W z h u t) = patchCode W z (Wide.Select.packet R hh T j vs u t) := by
  have key (x : Wide.Address M Q h) :
      get (publicCode W z (Wide.allKeys T)) (Wide.code M Q h x).val = W.pk z (T x) := by
    rw [publicCode, get_arr, Wide.allKeys, Equiv.symm_apply_apply]
  have personal := key (Wide.focus j ⟨0, hh⟩)
  rw [focus_id] at personal
  simp only [makePatch, patchCode, Wide.Select.packet, personal, List.map_reverse, List.map_ofFn]
  apply congrArg (pair _)
  apply congrArg (encList encBits)
  apply congrArg List.reverse
  apply (encList encBits).injective
  apply tab_eq
  intro i
  have spare := key (Wide.spare j i)
  rw [spare_id] at spare
  rw [spare, siblingsCode, get_arr, targetList_value, pathCode, get_arr]
  exact projectKey_value W z R hh j T (Wide.targets T j u t i) (vs i)

def clipPatch (Q h op depth : Nat) (a : Word) : Word :=
  let kept := (list (right a)).reverse.take (Plain.width Q h op depth)
  pair (left a) (encList encBits kept.reverse)

theorem clipPatch_value (W : Wire P) (z Q h op depth : Nat) (a : Patch (P z)) :
    clipPatch Q h op depth (patchCode W z a) =
      patchCode W z {a with layers := (a.layers.reverse.take (Plain.width Q h op depth)).reverse} := by
  have read (l : List Word) : list (encList encBits l) = l :=
    (Decoder.list Decoder.bits).decode_enc _
  simp only [clipPatch, patchCode, left_pair, right_pair, read, List.map_reverse, List.map_take]

variable {A : Type} {enc : A ↪ Word}

@[fun_prop] theorem targetList_time {fallback peers : A → Word}
    (hfb : ComputableInPolyTime fallback enc encBits)
    (hps : ComputableInPolyTime peers enc encBits) :
    ComputableInPolyTime (fun x ↦ targetList (fallback x) (peers x)) enc encBits := by
  have one := tab_time (f := fun x _ ↦ fallback x) (.const 1)
    (hfb.comp (ComputableInPolyTime.fst enc encUnary))
  exact ((len_time hps).decide_eq' (.const 0)).ite_decide one hps

@[fun_prop] theorem makePatch_time {M Q h j : A → Nat} {a : A → MaskCode}
    {table vs siblings : A → Word}
    (hM : ComputableInPolyTime M enc encUnary) (hQ : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (ha : ComputableInPolyTime a enc maskEncoding)
    (hj : ComputableInPolyTime j enc encUnary) (ht : ComputableInPolyTime table enc encBits)
    (hvs : ComputableInPolyTime vs enc encBits)
    (hsiblings : ComputableInPolyTime siblings enc encBits) :
    ComputableInPolyTime
      (fun x ↦ makePatch (M x) (Q x) (h x) (a x) (j x) (table x) (vs x) (siblings x))
      enc encBits := by
  have personal := get_time ht (focusId_time hM hQ hh hj (.const 0))
  have base := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have spare := spareId_time (hM.comp base) (hh.comp base) (hj.comp base) i
  have peers := targetList_time (get_time (ht.comp base) spare) (get_time (hsiblings.comp base) i)
  have layer := projectKey_time (hM.comp base) (hQ.comp base) (hh.comp base) (ha.comp base)
    (hj.comp base) (ht.comp base) peers (get_time (hvs.comp base) i)
  have layers := (listReverse encBits).comp (mapWith layer id' (unary_range' hh))
  exact pair_time personal (layers.of_enc_eq fun _ ↦ rfl)

@[fun_prop] theorem clipPatch_time {Q h op depth : A → Nat} {a : A → Word}
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hop : ComputableInPolyTime op enc encUnary) (hd : ComputableInPolyTime depth enc encUnary)
    (ha : ComputableInPolyTime a enc encBits) :
    ComputableInPolyTime (fun x ↦ clipPatch (Q x) (h x) (op x) (depth x) (a x)) enc encBits := by
  have ok := decide_and (unary_lt' (.const 0) hop)
    (decide_and (unary_le' hop (unary_add' hQ (.const 1))) (unary_lt' hd hh))
  have width := ok.ite_decide hd (.const 0)
  have layers := (Decoder.list Decoder.bits).computableInPolyTime.comp (right_time ha)
  have reverse := listReverse encBits
  have kept := reverse.comp (listTakeWithInput (reverse.comp layers) width)
  exact pair_time (left_time ha) (kept.of_enc_eq fun _ ↦ rfl)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
