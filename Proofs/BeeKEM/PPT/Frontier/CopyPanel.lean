module

public import Proofs.BeeKEM.PPT.Frontier.CopyFrames

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def panelPath (alg : Local) (box : Seal) (z M Q H j : Nat) (names rows peers : Word) : Word :=
  let root := right (left (get rows j))
  let cells := restLayers M Q H names rows peers j
  tab H fun l ↦
    let parent := left (parentPair root cells l)
    let focus := get peers (focusId M Q H j l)
    let boxes := tab (len peers) fun i ↦
      pair (get peers i) (layerLocalBox alg box z M Q H j l names rows peers i)
    pair parent (pair focus boxes)

def panel (p : Inputs S W m q r) (b : Boxes p) (z j : Nat) (w : Word) : Word :=
  let draw := left (left (left w))
  let names := left draw
  let rows := right draw
  let peers := Training.poolWord names
  let vs := panelPath p.program b.encrypt z (m z) (q z) (Varying.height q z) j names rows peers
  pair peers (pair w (pair vs (get (right w) j)))

section Time

variable {A : Type} {enc : A ↪ Word} {z M Q H j : A → Nat} {w names rows peers : A → Word}

private theorem panelPath_time (p : Inputs S W m q r) (b : Boxes p)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime H enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hn : ComputableInPolyTime names enc encBits)
    (hr : ComputableInPolyTime rows enc encBits) (ht : ComputableInPolyTime peers enc encBits) :
    ComputableInPolyTime (fun a ↦ panelPath p.program b.encrypt (z a) (M a) (Q a) (H a) (j a)
      (names a) (rows a) (peers a)) enc encBits := by
  have root := right_time (left_time (get_time hr hj))
  have cells := restLayers_time hM hQ hh hn hr ht hj
  unfold panelPath
  refine tab_time hh ?_
  have base := ComputableInPolyTime.fst enc encUnary
  have l := ComputableInPolyTime.snd enc encUnary
  have parent := left_time (parentPair_time (root.comp base) (cells.comp base) l)
  have focus := get_time (ht.comp base)
    (focusId_time (hM.comp base) (hQ.comp base) (hh.comp base) (hj.comp base) l)
  refine pair_time parent (pair_time focus (tab_time (len_time (ht.comp base)) ?_))
  have outer := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have i := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  have a := base.comp outer
  exact pair_time (get_time (ht.comp a) i)
    (layerLocalBox_time p.good.time b.time (hz.comp a) (hM.comp a) (hQ.comp a) (hh.comp a)
      (hj.comp a) (l.comp outer) (hn.comp a) (hr.comp a) (ht.comp a) i)

private theorem peers_time (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a ↦ Training.poolWord (w a)) enc encBits := by
  unfold Training.poolWord
  refine tab_time (len_time hw) ?_
  exact left_time (get_time (hw.comp (ComputableInPolyTime.fst enc encUnary))
    (ComputableInPolyTime.snd enc encUnary))

@[fun_prop] theorem panel_time (p : Inputs S W m q r) (b : Boxes p)
    {A : Type} {enc : A ↪ Word} {z j : A → Nat} {w : A → Word}
    (hz : ComputableInPolyTime z enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a ↦ panel p b (z a) (j a) (w a)) enc encBits := by
  have draw := left_time (left_time (left_time hw))
  have peers := peers_time (left_time draw)
  have vs := panelPath_time p b hz (p.size.members.comp hz) (p.size.queries.comp hz)
    (p.size.height.comp hz) hj (left_time draw) (right_time draw) peers
  exact pair_time peers (pair_time hw (pair_time vs (get_time (right_time hw) hj)))

end Time

private theorem peers_value (S : Setup P bits) (W : Wire P) (z : Nat) {M Q H : Nat}
    (x : Draw (P z) M Q H) :
    Training.poolWord (namesCode S W z x) = publicCode W z (Wide.allKeys (Wide.table x)) := by
  rw [Training.poolWord,namesCode,len_arr,publicCode]
  apply tab_eq
  intro a
  rw [get_arr,pairCode,left_pair]
  rfl

private theorem panelPath_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {M Q H : Nat}
    (x : Draw (P z) M Q H) (j : Wide.Slot Q) :
    panelPath p.program b.encrypt z M Q H j.val (namesCode S W z x) (tapesCode p z x)
      (publicCode W z (Wide.allKeys (Wide.table x))) = pathCode W z (frames x j) := by
  let T := Wide.table x
  have size : len (publicCode W z (Wide.allKeys T)) = Wide.count M Q H := len_arr _
  unfold panelPath pathCode
  apply tab_eq
  intro l
  have parent : left (parentPair (right (left (get (tapesCode p z x) j.val)))
      (restLayers M Q H (namesCode S W z x) (tapesCode p z x) (publicCode W z (Wide.allKeys T))
        j.val) l.val) =
      W.pk z (Wide.parentAt (Wide.root x j) (Wide.cells T x j) l).1 := by
    rw [restLayers_value p z x T j,tapesCode,get_arr,left_pair,right_pair,
      layerParent_value p z (Wide.root x j) (Wide.cells T x j) l,pairCode,left_pair]
  have focus : get (publicCode W z (Wide.allKeys T)) (focusId M Q H j.val l.val) =
      W.pk z (T (Wide.focus j l)) := by
    rw [← focus_id M j l,publicCode,get_arr,Wide.allKeys,Equiv.symm_apply_apply]
  rw [parent,focus,size]
  simp only [frames,versionCode,List.map_ofFn]
  apply congrArg (pair _)
  apply congrArg (pair _)
  apply tab_eq
  intro i
  rw [layerLocalBox_value p b z T x j l i,publicCode,get_arr]
  rfl

theorem panel_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) (j : Wide.Slot (q z))
    (s : Plain.Tapes P bits m q (Varying.height q) z) :
    panel p b z j.val (p.reserve.code z s) =
      rawViewCode W z (Training.pool s.1.1.1) (p.reserve.code z s)
        (frames s.1.1.1 j) (s.2 j) := by
  simp only [panel,reserve_value,left_pair,right_pair,peers_value,panelPath_value,gridCode,get_arr]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
