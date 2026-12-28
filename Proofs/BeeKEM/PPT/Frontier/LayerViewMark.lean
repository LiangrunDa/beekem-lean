module

public import Proofs.BeeKEM.PPT.Frontier.ScreenFinal
public import Proofs.BeeKEM.Security.SelectLevelsCompile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select

abbrev ProfileCode := MaskCode × Word

def profileEncoding := encProd maskEncoding encBits

def profileCode {M Q : Nat} (R : Levels.Profile M Q) : ProfileCode :=
  (maskBits R.leaves,arr fun s ↦ unaryWord (R.keep s))

def layerKeep (a : ProfileCode) (i : Nat) := (get a.2 i).length

def layerMark (M Q h : Nat) (a : ProfileCode) (id : Nat) : Bool :=
  if id < M + 1 then readBit a.1.1 id
  else
    let offset := id - (M + 1)
    let width := (Q + 1) * h
    let index := offset - width
    if offset < width then true else decide (index % h < layerKeep a (index / h))

section Correct

variable {M Q h : Nat}

theorem layerKeep_value (R : Levels.Profile M Q) (i : Wide.Slot Q) :
    layerKeep (profileCode R) i.val = R.keep i := by
  simp only [layerKeep, profileCode, get_arr, unaryWord_length]

theorem layerMark_value (R : Levels.Profile M Q) (x : Wide.Address M Q h) :
    layerMark M Q h (profileCode R) (Wide.code M Q h x).val = R.mark x := by
  rcases x with a | ⟨s,l⟩ | ⟨s,l⟩
  · change layerMark M Q h (profileCode R) a.val = R.initial a
    rw [layerMark, ite_eq_left a.isLt]
    exact readBit_ofFn R.initial a
  · have lt : s.val * h + l.val < (Q + 1) * h := by
      calc
        _ < s.val * h + h := Nat.add_lt_add_left l.isLt _
        _ = (s.val + 1) * h := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ s.isLt
    change layerMark M Q h (profileCode R) (Wide.code M Q h (Wide.spare s l)).val = true
    simp only [spare_id, spareId, layerMark, ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left, ite_eq_left lt]
  · change layerMark M Q h (profileCode R) (Wide.code M Q h (Wide.focus s l)).val =
      decide (l.val < R.keep s)
    simp only [focus_id, focusId, layerMark, ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left]
    rw [Nat.mul_add_mod_of_lt l.isLt, Nat.mul_comm s.val h, Nat.mul_add_div (Nat.zero_lt_of_lt l.isLt),
      Nat.div_eq_of_lt l.isLt, Nat.add_zero, layerKeep_value]

end Correct

variable {A : Type} {enc : A ↪ Word} {M Q h i id : A → Nat} {a : A → ProfileCode}

@[fun_prop] theorem layerKeep_time (ha : ComputableInPolyTime a enc profileEncoding)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ layerKeep (a x) (i x)) enc encUnary :=
  length_bits.comp (get_time ha.snd' hi)

@[fun_prop] theorem layerMark_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding) (hid : ComputableInPolyTime id enc encUnary) :
    ComputableInPolyTime (fun x ↦ layerMark (M x) (Q x) (h x) (a x) (id x)) enc encBool := by
  have first := unary_add' hM (.const 1)
  have offset := unary_sub' hid first
  have width := unary_mul' (unary_add' hQ (.const 1)) hh
  have index := unary_sub' offset width
  have slot := unary_div' index hh
  have depth := unary_mod' index hh
  exact (unary_lt' hid first).ite_decide (readBit_time.comp (ha.fst'.fst'.prod hid))
    ((unary_lt' offset width).ite_decide (.const true) (unary_lt' depth (layerKeep_time ha slot)))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
