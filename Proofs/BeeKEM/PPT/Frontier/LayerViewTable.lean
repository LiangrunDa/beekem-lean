module

public import Proofs.BeeKEM.PPT.Frontier.LayerViewMark

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def layerTable (M Q h : Nat) (a : ProfileCode) (j : Nat) (names pool vs : Word) : Word :=
  let shared := rebuildTable M Q h a.1 j names pool vs
  tab (len names) fun i ↦
    if layerMark M Q h a i then get shared i else left (get names i)

theorem layerTable_value (S : Setup P bits) (W : Wire P) (z : Nat) {M Q h : Nat}
    (R : Levels.Profile M Q) (j : Wide.Slot Q) (x : Draw (P z) M Q h)
    (ps : Wide.Index M Q h → (P z).PK) (vs : Fin h → Version (P z)) :
    layerTable M Q h (profileCode R) j.val (namesCode S W z x) (publicCode W z ps)
      (pathCode W z vs) = publicCode W z (Wide.allKeys (Levels.rebuild R j x ps vs)) := by
  have leaves : (profileCode R).1 = maskBits R.leaves := rfl
  simp only [layerTable, leaves, rebuildTable_value]
  simp only [namesCode, len_arr, publicCode]
  apply tab_eq
  intro i
  obtain ⟨a,rfl⟩ := (Wide.code M Q h).surjective i
  simp only [layerMark_value, get_arr, Wide.allKeys, Equiv.symm_apply_apply,
    pairCode, left_pair, Wide.Select.rebuild, fromSlot, Levels.rebuild, Levels.fromSlot]
  by_cases on : R.mark a = true
  · rw [ite_eq_left on, ite_eq_left (Levels.leaves_cover R on), ite_eq_left on]
  · rw [ite_eq_right on, ite_eq_right on]
    rfl

@[fun_prop] theorem layerTable_time {A : Type} {enc : A ↪ Word}
    {M Q h j : A → Nat} {a : A → ProfileCode} {names pool vs : A → Word}
    (hM : ComputableInPolyTime M enc encUnary) (hQ : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (ha : ComputableInPolyTime a enc profileEncoding)
    (hj : ComputableInPolyTime j enc encUnary) (hnames : ComputableInPolyTime names enc encBits)
    (hpool : ComputableInPolyTime pool enc encBits) (hvs : ComputableInPolyTime vs enc encBits) :
    ComputableInPolyTime
      (fun x ↦ layerTable (M x) (Q x) (h x) (a x) (j x) (names x) (pool x) (vs x))
      enc encBits := by
  have shared := rebuildTable_time hM hQ hh ha.fst' hj hnames hpool hvs
  unfold layerTable
  refine tab_time (len_time hnames) ?_
  have base := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have bit := layerMark_time (hM.comp base) (hQ.comp base) (hh.comp base) (ha.comp base) i
  exact bit.ite (get_time (shared.comp base) i) (left_time (get_time (hnames.comp base) i))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
