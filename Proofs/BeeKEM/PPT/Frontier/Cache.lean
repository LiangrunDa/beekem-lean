module

public import Proofs.BeeKEM.PPT.Frontier.Rest

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def cacheCode (W : Wire P) (z : Nat) {M Q h : Nat} (C : Wide.Meter.Cache (P z) M Q h) : Word :=
  pair (publicCode W z (Wide.allKeys C.book)) (arr fun s ↦ pathCode W z (C.rows s))

def makeCache (alg : Local) (box : Seal) (z M Q h : Nat) (a : MaskCode) (j : Nat)
    (names rows pool vs fill : Word) : Word :=
  let book := rebuildTable M Q h a j names pool vs
  pair book (tab (Q + 1) fun s ↦
    if s = j then vs else restPath alg box z M Q h a j names rows book fill s)

theorem makeCache_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {M Q h : Nat}
    (R : Mask M Q) (j : Wide.Slot Q) (x : Draw (P z) M Q h)
    (ps : Wide.Index M Q h → (P z).PK) (vs : Fin h → Version (P z)) (fill : (P z).SK) :
    makeCache p.program b.encrypt z M Q h (maskBits R) j.val (namesCode S W z x)
        (tapesCode p z x) (publicCode W z ps) (pathCode W z vs) (message S z fill) =
      cacheCode W z (Wide.Select.Meter.prepare R fill j ps x vs).value := by
  simp only [makeCache, rebuildTable_value, cacheCode, Wide.Select.Meter.prepare,
    Wide.Select.Meter.register_value, Cost.Path.table_value]
  apply congrArg (pair _)
  apply tab_eq
  intro s
  rw [Wide.Select.Meter.cacheRow_value]
  by_cases eq : s = j
  · rw [ite_eq_left (congrArg Fin.val eq), ite_eq_left eq]
  rw [ite_eq_right (mt Fin.ext eq), ite_eq_right eq]
  exact restPath_value p b z R j x _ fill s

@[fun_prop] theorem makeCache_time {A : Type} {enc : A ↪ Word} {alg : Local} {box : Seal}
    {z M Q h j : A → Nat} {a : A → MaskCode} {names rows pool vs fill : A → Word}
    (time : LocalTime alg) (fast : SealTime box)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc maskEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (hnames : ComputableInPolyTime names enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (hpool : ComputableInPolyTime pool enc encBits) (hvs : ComputableInPolyTime vs enc encBits)
    (hfill : ComputableInPolyTime fill enc encBits) :
    ComputableInPolyTime (fun x ↦ makeCache alg box (z x) (M x) (Q x) (h x) (a x) (j x)
      (names x) (rows x) (pool x) (vs x) (fill x)) enc encBits := by
  have book := rebuildTable_time hM hQ hh ha hj hnames hpool hvs
  unfold makeCache
  refine pair_time book (tab_time (unary_add' hQ (.const 1)) ?_)
  have base := ComputableInPolyTime.fst enc encUnary
  have s := ComputableInPolyTime.snd enc encUnary
  have path := restPath_time time fast (hz.comp base) (hM.comp base) (hQ.comp base)
    (hh.comp base) (ha.comp base) (hj.comp base) (hnames.comp base) (hrows.comp base)
    (book.comp base) (hfill.comp base) s
  exact (s.decide_eq' (hj.comp base)).ite_decide (hvs.comp base) path

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
