module

public import Proofs.BeeKEM.PPT.Frontier.LayerPatchProject

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def layerPatch (alg : Local) (box : Seal) (z M Q h : Nat) (a : ProfileCode) (j : Nat)
    (names rows table vs siblings : Word) : Word :=
  let personal := get table (focusId M Q h j 0)
  let layers := (List.range h).map fun i ↦
    let peers := targetList (get table (spareId M h j i)) (get siblings i)
    layerProject alg box z M Q h a j i names rows table peers (get vs i)
  pair personal (encList encBits layers.reverse)

theorem layerPatch_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {M Q h : Nat}
    (R : Levels.Profile M Q) (hh : 0 < h) (T : Wide.Table (P z) M Q h)
    (x : Draw (P z) M Q h) (j : Wide.Slot Q) (vs : Fin h → Version (P z))
    (u : User M) (t : Tree (User M) (P z)) :
    layerPatch p.program b.encrypt z M Q h (profileCode R) j.val
      (namesCode S W z x) (tapesCode p z x) (publicCode W z (Wide.allKeys T)) (pathCode W z vs)
      (siblingsCode W z h u t) = patchCode W z (Levels.packet R hh T x j vs u t) := by
  have key (a : Wide.Address M Q h) :
      get (publicCode W z (Wide.allKeys T)) (Wide.code M Q h a).val = W.pk z (T a) := by
    rw [publicCode, get_arr, Wide.allKeys, Equiv.symm_apply_apply]
  have personal := key (Wide.focus j ⟨0,hh⟩)
  rw [focus_id] at personal
  simp only [layerPatch, patchCode, Levels.packet, personal, List.map_reverse, List.map_ofFn]
  apply congrArg (pair _)
  apply congrArg (encList encBits)
  apply congrArg List.reverse
  apply (encList encBits).injective
  apply tab_eq
  intro i
  have spare := key (Wide.spare j i)
  rw [spare_id] at spare
  rw [spare, siblingsCode, get_arr, targetList_value, pathCode, get_arr]
  exact layerProject_value p b z R hh j T x i (Wide.targets T j u t i) (vs i)

variable {A : Type} {enc : A ↪ Word} {alg : Local} {box : Seal}
    {z M Q h j : A → Nat} {a : A → ProfileCode} {names rows table vs siblings : A → Word}

@[fun_prop] theorem layerPatch_time (time : LocalTime alg) (fast : SealTime box)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (hnames : ComputableInPolyTime names enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (htable : ComputableInPolyTime table enc encBits)
    (hvs : ComputableInPolyTime vs enc encBits)
    (hsiblings : ComputableInPolyTime siblings enc encBits) :
    ComputableInPolyTime (fun x ↦ layerPatch alg box (z x) (M x) (Q x) (h x) (a x)
      (j x) (names x) (rows x) (table x) (vs x) (siblings x)) enc encBits := by
  have personal := get_time htable (focusId_time hM hQ hh hj (.const 0))
  have base := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have spare := spareId_time (hM.comp base) (hh.comp base) (hj.comp base) i
  have peers := targetList_time (get_time (htable.comp base) spare) (get_time (hsiblings.comp base) i)
  have layer := layerProject_time time fast (hz.comp base) (hM.comp base) (hQ.comp base)
    (hh.comp base) (ha.comp base) (hj.comp base) i (hnames.comp base) (hrows.comp base)
    (htable.comp base) peers (get_time (hvs.comp base) i)
  have layers := (listReverse encBits).comp (mapWith layer id' (unary_range' hh))
  exact pair_time personal (layers.of_enc_eq fun _ ↦ rfl)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
