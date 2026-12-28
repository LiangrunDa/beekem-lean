module

public import Proofs.BeeKEM.PPT.Frontier.LayerPatchRoute

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def layerLocalBox (alg : Local) (box : Seal) (z M Q h j l : Nat)
    (names rows table : Word) (i : Nat) : Word :=
  let root := right (left (get rows j))
  let cells := restLayers M Q h names rows table j
  let msg := right (parentPair root cells l)
  let pk := get table (focusId M Q h j l)
  let sk := right (get names i)
  let key := alg.share (z,pk,sk)
  let coin := get (right (get (right (get rows j)) l)) i
  box (((z,msg),key),coin)

theorem layerParent_value (p : Inputs S W m q r) (z : Nat) {M Q h : Nat}
    (root : Batch.Pair (P z)) (v : Wide.Cells (P z) M Q h) (l : Fin h) :
    parentPair (pairCode S W z root) (layersCode p z v) l.val =
      pairCode S W z (Wide.parentAt root v l) := by
  unfold parentPair layersCode Wide.parentAt
  rw [len_arr]
  split
  · rename_i lt
    rw [get_arr_of_lt _ lt, rowCode, left_pair]
  · rfl

theorem layerLocalBox_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {M Q h : Nat}
    (T : Wide.Table (P z) M Q h) (x : Draw (P z) M Q h) (j : Wide.Slot Q) (l : Fin h)
    (i : Wide.Index M Q h) :
    layerLocalBox p.program b.encrypt z M Q h j.val l.val (namesCode S W z x)
      (tapesCode p z x) (publicCode W z (Wide.allKeys T)) i.val =
      W.ct z (Levels.localBox T x j l i) := by
  simp only [layerLocalBox]
  rw [restLayers_value p z x T j, tapesCode, get_arr, left_pair, right_pair,
    layerParent_value p z (Wide.root x j) (Wide.cells T x j) l]
  simp only [← focus_id M j l, publicCode, Wide.allKeys, Equiv.symm_apply_apply,
    namesCode, pairCode, extraCode, right_pair, get_arr]
  rw [p.good.share]
  exact b.ok z _ _ _

variable {A : Type} {enc : A ↪ Word} {alg : Local} {box : Seal}
    {z M Q h j l i : A → Nat} {names rows table : A → Word}

@[fun_prop] theorem layerLocalBox_time (time : LocalTime alg) (fast : SealTime box)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hl : ComputableInPolyTime l enc encUnary)
    (hn : ComputableInPolyTime names enc encBits) (hr : ComputableInPolyTime rows enc encBits)
    (ht : ComputableInPolyTime table enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ layerLocalBox alg box (z x) (M x) (Q x) (h x) (j x) (l x)
      (names x) (rows x) (table x) (i x)) enc encBits := by
  have row := get_time hr hj
  have root := right_time (left_time row)
  have cells := restLayers_time hM hQ hh hn hr ht hj
  have msg := right_time (parentPair_time root cells hl)
  have pk := get_time ht (focusId_time hM hQ hh hj hl)
  have sk := right_time (get_time hn hi)
  have key := time.share.comp (hz.prod (pk.prod sk))
  have coin := get_time (right_time (get_time (right_time row) hl)) hi
  unfold SealTime at fast
  exact fast.comp (((hz.prod msg).prod key).prod coin)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
