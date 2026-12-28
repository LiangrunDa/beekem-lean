module

public import Proofs.BeeKEM.PPT.Frontier.Reserve
public import Proofs.BeeKEM.PPT.Frontier.Mark

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def flavor (S : Setup P bits) (flex : Bool) (z : Nat) : MapKey (P z) (bits z) :=
  if flex then derived (S.enc z) else plain (S.e z)

def makeGrid (alg : Local) (flex : Bool) (z M Q h : Nat) (a : MaskCode) (j : Nat)
    (names rows grid keys : Word) : Word :=
  tab (Q + 1) fun s ↦
    if s = j then keys
    else if decide (s < j) && readBit a.2 s then get grid s
    else tab h fun l ↦
      let sk := right (get names (focusId M Q h s l))
      if flex then alg.share (z, left (left (get rows s)), sk) else sk

theorem makeGrid_value (p : Inputs S W m q r) (flex : Bool) (z : Nat) {M Q h : Nat}
    (R : Mask M Q) (j : Wide.Slot Q) (x : Draw (P z) M Q h) (a : Plain.Grid (bits z) Q h)
    (us : Fin h → Bits (bits z)) :
    makeGrid p.program flex z M Q h (maskBits R) j.val (namesCode S W z x)
        (tapesCode p z x) (gridCode a) (arr fun i ↦ List.ofFn (us i)) =
      gridCode (Wide.Select.blend (flavor S flex z) R x a j us) := by
  rw [makeGrid, gridCode, gridCode, Wide.Select.blend]
  apply tab_eq
  intro s
  by_cases eq : s = j
  · subst s
    rw [ite_eq_left rfl, Function.update_self]
  rw [ite_eq_right (mt Fin.ext eq), Function.update_of_ne eq, Wide.Select.matrix]
  simp only [maskBits, readBit_ofFn, Bool.and_eq_true, decide_eq_true_eq]
  split
  · rw [get_arr]
  apply tab_eq
  intro l
  rw [← focus_id M s l, namesCode, get_arr, Equiv.symm_apply_apply, pairCode, right_pair,
    tapesCode, get_arr, left_pair, left_pair]
  cases flex
  · rfl
  · exact p.good.share z _ _

variable {A : Type} {enc : A ↪ Word} {alg : Local} {z M Q h j : A → Nat}
    {a : A → MaskCode} {names rows grid keys : A → Word}

@[fun_prop] theorem makeGrid_time (time : LocalTime alg) (flex : Bool)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc maskEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (hnames : ComputableInPolyTime names enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (hgrid : ComputableInPolyTime grid enc encBits) (hkeys : ComputableInPolyTime keys enc encBits) :
    ComputableInPolyTime (fun x ↦ makeGrid alg flex (z x) (M x) (Q x) (h x) (a x) (j x)
      (names x) (rows x) (grid x) (keys x)) enc encBits := by
  unfold makeGrid
  apply tab_time (unary_add' hQ (.const 1))
  have base := ComputableInPolyTime.fst enc encUnary
  have s := ComputableInPolyTime.snd enc encUnary
  have flag := readBit_time.comp ((ha.snd'.comp base).prod s)
  have keep := bool_and' (unary_lt' s (hj.comp base)) flag
  refine (s.decide_eq' (hj.comp base)).ite_decide (hkeys.comp base)
    (keep.ite (get_time (hgrid.comp base) s) ?_)
  apply tab_time (hh.comp base)
  have row := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have l := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  have src := base.comp row
  have id := focusId_time (hM.comp src) (hQ.comp src) (hh.comp src) (s.comp row) l
  have sk := right_time (get_time (hnames.comp src) id)
  have tag := left_time (left_time (get_time (hrows.comp src) (s.comp row)))
  cases flex
  · exact sk
  · exact time.share.comp ((hz.comp src).prod (tag.prod sk))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
