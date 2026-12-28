module

public import Proofs.BeeKEM.PPT.Frontier.LayerViewMark

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

open IdealSecret (Bits)

def layerGrid (alg : Local) (flex : Bool) (z M Q h : Nat) (a : ProfileCode) (j : Nat)
    (names rows grid aux keys : Word) : Word :=
  tab (Q+1) fun s ↦ tab h fun l ↦
    let sk := right (get names (focusId M Q h s l))
    let tag := if s = j then aux else left (left (get rows s))
    let raw := if flex then alg.share (z,tag,sk) else sk
    if s = j then
      if l < layerKeep a s then get keys l else raw
    else if s < j ∧ l < layerKeep a s then get (get grid s) l else raw

theorem layerGrid_value (p : Inputs S W m q r) (flex : Bool) (z : Nat) {M Q h : Nat}
    (R : Levels.Profile M Q) (j : Wide.Slot Q) (x : Draw (P z) M Q h)
    (a : Plain.Grid (bits z) Q h) (aux : (P z).PK) (us : Fin h → Bits (bits z)) :
    layerGrid p.program flex z M Q h (profileCode R) j.val (namesCode S W z x)
        (tapesCode p z x) (gridCode a) (W.pk z aux) (arr fun i ↦ List.ofFn (us i)) =
      gridCode (Levels.blend (flavor S flex z) R x a j aux us) := by
  rw [layerGrid, gridCode, gridCode, Levels.blend]
  apply tab_eq
  intro s
  apply tab_eq
  intro l
  simp only [layerKeep_value, ← focus_id M s l, namesCode, get_arr, Equiv.symm_apply_apply,
    pairCode, right_pair, tapesCode, left_pair]
  by_cases eq : s = j
  · subst s
    simp only [ite_true, Function.update_self]
    by_cases lt : l.val < R.keep j
    · rw [ite_eq_left lt, ite_eq_left lt]
    rw [ite_eq_right lt, ite_eq_right lt]
    cases flex
    · rfl
    · exact p.good.share z _ _
  simp only [ite_eq_right (mt Fin.ext eq), Function.update_of_ne eq, Levels.matrix]
  by_cases lt : s.val < j.val ∧ l.val < R.keep s
  · rw [ite_eq_left lt, ite_eq_left lt]
  rw [ite_eq_right lt, ite_eq_right lt]
  cases flex
  · rfl
  · exact p.good.share z _ _

variable {A : Type} {enc : A ↪ Word} {alg : Local} {z M Q h j : A → Nat}
    {a : A → ProfileCode} {names rows grid aux keys : A → Word}

@[fun_prop] theorem layerGrid_time (time : LocalTime alg) (flex : Bool)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (hnames : ComputableInPolyTime names enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (hgrid : ComputableInPolyTime grid enc encBits) (haux : ComputableInPolyTime aux enc encBits)
    (hkeys : ComputableInPolyTime keys enc encBits) :
    ComputableInPolyTime (fun x ↦ layerGrid alg flex (z x) (M x) (Q x) (h x) (a x) (j x)
      (names x) (rows x) (grid x) (aux x) (keys x)) enc encBits := by
  unfold layerGrid
  apply tab_time (unary_add' hQ (.const 1))
  have base := ComputableInPolyTime.fst enc encUnary
  apply tab_time (hh.comp base)
  have row := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have l := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  have src := base.comp row
  have s := (ComputableInPolyTime.snd enc encUnary).comp row
  have same := s.decide_eq' (hj.comp src)
  have sel := unary_lt' l (layerKeep_time (ha.comp src) s)
  have first := decide_and (unary_lt' s (hj.comp src)) sel
  have id := focusId_time (hM.comp src) (hQ.comp src) (hh.comp src) s l
  have sk := right_time (get_time (hnames.comp src) id)
  have localTag := left_time (left_time (get_time (hrows.comp src) s))
  have tag := same.ite_decide (haux.comp src) localTag
  have key := get_time (hkeys.comp src) l
  have cell := get_time (get_time (hgrid.comp src) s) l
  cases flex
  · exact same.ite_decide (sel.ite_decide key sk) (first.ite_decide cell sk)
  · have raw := time.share.comp ((hz.comp src).prod (tag.prod sk))
    exact same.ite_decide (sel.ite_decide key raw) (first.ite_decide cell raw)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
