module

public import Proofs.BeeKEM.PPT.Frontier.LayerViewTable
public import Proofs.BeeKEM.PPT.Frontier.LayerViewGrid

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def layerRest (alg : Local) (box : Seal) (z M Q h : Nat) (a : ProfileCode) (j : Nat)
    (names rows book fill : Word) (s : Nat) : Word :=
  let cut := if s < j then min h (layerKeep a s) else 0
  makePath alg box z (right (left (get rows s))) (restLayers M Q h names rows book s) book fill cut

theorem layerRest_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {M Q h : Nat}
    (R : Levels.Profile M Q) (j : Wide.Slot Q) (x : Draw (P z) M Q h)
    (T : Wide.Table (P z) M Q h) (fill : (P z).SK) (s : Wide.Slot Q) :
    layerRest p.program b.encrypt z M Q h (profileCode R) j.val (namesCode S W z x)
        (tapesCode p z x) (publicCode W z (Wide.allKeys T)) (message S z fill) s.val =
      pathCode W z (Levels.rest R fill j.val T x s) := by
  unfold layerRest
  rw [restLayers_value, tapesCode, get_arr, left_pair, right_pair, layerKeep_value]
  exact makePath_value p b z (Wide.root x s) (Wide.cells T x s) (Wide.allKeys T) fill _

def layerCache (alg : Local) (box : Seal) (z M Q h : Nat) (a : ProfileCode) (j : Nat)
    (names rows pool vs fill : Word) : Word :=
  let book := layerTable M Q h a j names pool vs
  pair book (tab (Q+1) fun s ↦
    let rest := layerRest alg box z M Q h a j names rows book fill s
    tab h fun l ↦ if s = j ∧ l < layerKeep a j then get vs l else get rest l)

theorem layerCache_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {M Q h : Nat}
    (R : Levels.Profile M Q) (j : Wide.Slot Q) (x : Draw (P z) M Q h)
    (ps : Wide.Index M Q h → (P z).PK) (vs : Fin h → Version (P z)) (fill : (P z).SK) :
    layerCache p.program b.encrypt z M Q h (profileCode R) j.val (namesCode S W z x)
        (tapesCode p z x) (publicCode W z ps) (pathCode W z vs) (message S z fill) =
      let book := Levels.rebuild R j x ps vs
      pair (publicCode W z (Wide.allKeys book)) (arr fun s ↦ pathCode W z
        (fun l ↦ if s = j ∧ l.val < R.keep j then vs l else Levels.rest R fill j.val book x s l)) := by
  simp only [layerCache, layerTable_value]
  apply congrArg (pair _)
  apply tab_eq
  intro s
  rw [layerRest_value p b z R j x _ fill s]
  unfold pathCode
  apply tab_eq
  intro l
  simp only [layerKeep_value, get_arr, Fin.val_inj]
  split <;> rfl

variable {A : Type} {enc : A ↪ Word} {alg : Local} {box : Seal}
    {z M Q h j s : A → Nat} {a : A → ProfileCode} {names rows book pool vs fill : A → Word}

@[fun_prop] theorem layerRest_time (time : LocalTime alg) (fast : SealTime box)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (hnames : ComputableInPolyTime names enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (hbook : ComputableInPolyTime book enc encBits) (hfill : ComputableInPolyTime fill enc encBits)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x ↦ layerRest alg box (z x) (M x) (Q x) (h x) (a x) (j x)
      (names x) (rows x) (book x) (fill x) (s x)) enc encBits := by
  have root := right_time (left_time (get_time hrows hs))
  have layers := restLayers_time hM hQ hh hnames hrows hbook hs
  have high := unary_min.comp (hh.prod (layerKeep_time ha hs))
  have cut := (unary_lt' hs hj).ite_decide high (.const 0)
  exact makePath_time time fast hz root layers hbook hfill cut

@[fun_prop] theorem layerCache_time (time : LocalTime alg) (fast : SealTime box)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (hnames : ComputableInPolyTime names enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (hpool : ComputableInPolyTime pool enc encBits) (hvs : ComputableInPolyTime vs enc encBits)
    (hfill : ComputableInPolyTime fill enc encBits) :
    ComputableInPolyTime (fun x ↦ layerCache alg box (z x) (M x) (Q x) (h x) (a x) (j x)
      (names x) (rows x) (pool x) (vs x) (fill x)) enc encBits := by
  have book := layerTable_time hM hQ hh ha hj hnames hpool hvs
  unfold layerCache
  refine pair_time book (tab_time (unary_add' hQ (.const 1)) ?_)
  have base := ComputableInPolyTime.fst enc encUnary
  have s := ComputableInPolyTime.snd enc encUnary
  have rest := layerRest_time time fast (hz.comp base) (hM.comp base) (hQ.comp base)
    (hh.comp base) (ha.comp base) (hj.comp base) (hnames.comp base) (hrows.comp base)
    (book.comp base) (hfill.comp base) s
  apply tab_time (hh.comp base)
  have row := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have l := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  have src := base.comp row
  have take := decide_and ((s.comp row).decide_eq' (hj.comp src))
    (unary_lt' l ((layerKeep_time ha hj).comp src))
  exact take.ite_decide (get_time (hvs.comp src) l) (get_time (rest.comp row) l)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
