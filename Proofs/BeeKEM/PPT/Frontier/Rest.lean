module

public import Proofs.BeeKEM.PPT.Frontier.Grid
public import Proofs.BeeKEM.PPT.Frontier.Table

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def restLayers (M Q h : Nat) (names rows peers : Word) (s : Nat) : Word :=
  tab h fun l ↦
    let i := focusId M Q h s l
    pair (pair (get peers i) (right (get names i))) (get (right (get rows s)) l)

def restPath (alg : Local) (box : Seal) (z M Q h : Nat) (a : MaskCode) (j : Nat)
    (names rows tab fill : Word) (s : Nat) : Word :=
  let cut := if decide (s < j) && readBit a.2 s then h else 0
  makePath alg box z (right (left (get rows s))) (restLayers M Q h names rows tab s) tab fill cut

theorem restLayers_value (p : Inputs S W m q r) (z : Nat) {M Q h : Nat}
    (x : Draw (P z) M Q h) (T : Wide.Table (P z) M Q h) (s : Wide.Slot Q) :
    restLayers M Q h (namesCode S W z x) (tapesCode p z x) (publicCode W z (Wide.allKeys T))
        s.val = layersCode p z (Wide.cells T x s) := by
  rw [restLayers, layersCode]
  apply tab_eq
  intro l
  simp only [← focus_id M s l, publicCode, namesCode, tapesCode, get_arr, Wide.allKeys,
    Equiv.symm_apply_apply, pairCode, right_pair]
  rfl

theorem restPath_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {M Q h : Nat}
    (R : Mask M Q) (j : Wide.Slot Q) (x : Draw (P z) M Q h)
    (T : Wide.Table (P z) M Q h) (fill : (P z).SK) (s : Wide.Slot Q) :
    restPath p.program b.encrypt z M Q h (maskBits R) j.val (namesCode S W z x)
        (tapesCode p z x) (publicCode W z (Wide.allKeys T)) (message S z fill) s.val =
      pathCode W z (Wide.Select.rest R fill j T x s) := by
  unfold restPath
  rw [restLayers_value, tapesCode, get_arr, left_pair, right_pair]
  simp only [maskBits, readBit_ofFn, Bool.and_eq_true, decide_eq_true_eq, Wide.Select.rest,
    Fin.lt_def]
  exact makePath_value p b z (Wide.root x s) (Wide.cells T x s) (Wide.allKeys T) fill _

variable {A : Type} {enc : A ↪ Word} {alg : Local} {box : Seal}
    {z M Q h j s : A → Nat} {a : A → MaskCode} {names rows tab fill : A → Word}

@[fun_prop] theorem restLayers_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hnames : ComputableInPolyTime names enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (htab : ComputableInPolyTime tab enc encBits) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x ↦ restLayers (M x) (Q x) (h x) (names x) (rows x) (tab x) (s x))
      enc encBits := by
  unfold restLayers
  apply tab_time hh
  have base := ComputableInPolyTime.fst enc encUnary
  have l := ComputableInPolyTime.snd enc encUnary
  have i := focusId_time (hM.comp base) (hQ.comp base) (hh.comp base) (hs.comp base) l
  have pk := get_time (htab.comp base) i
  have sk := right_time (get_time (hnames.comp base) i)
  have extra := get_time ((right_time (get_time hrows hs)).comp base) l
  exact pair_time (pair_time pk sk) extra

@[fun_prop] theorem restPath_time (time : LocalTime alg) (fast : SealTime box)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc maskEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (hnames : ComputableInPolyTime names enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (htab : ComputableInPolyTime tab enc encBits) (hfill : ComputableInPolyTime fill enc encBits)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x ↦ restPath alg box (z x) (M x) (Q x) (h x) (a x) (j x)
      (names x) (rows x) (tab x) (fill x) (s x)) enc encBits := by
  have root := right_time (left_time (get_time hrows hs))
  have layers := restLayers_time hM hQ hh hnames hrows htab hs
  have early := bool_and' (unary_lt' hs hj) (readBit_time.comp (ha.snd'.prod hs))
  exact makePath_time time fast hz root layers htab hfill (early.ite hh (.const 0))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
