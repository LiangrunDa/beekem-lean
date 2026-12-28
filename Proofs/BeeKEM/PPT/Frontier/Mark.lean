module

public import Proofs.BeeKEM.PPT.Frontier.Desk
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select

def spareId (M h s l : Nat) := M + 1 + (s * h + l)

def focusId (M Q h s l : Nat) := M + 1 + ((Q + 1) * h + (s * h + l))

def markAt (M Q h : Nat) (a : MaskCode) (id : Nat) : Bool :=
  if id < M + 1 then readBit a.1 id
  else
    let offset := id - (M + 1)
    let width := (Q + 1) * h
    if offset < width then true else readBit a.2 ((offset - width) / h)

section
variable {M Q h : Nat}

theorem init_id (h Q : Nat) (a : User M) : (Wide.code M Q h (Wide.init a)).val = a.val :=
  rfl

theorem spare_id (M : Nat) (s : Wide.Slot Q) (l : Fin h) :
    (Wide.code M Q h (Wide.spare s l)).val = spareId M h s.val l.val := by
  change M + 1 + (l.val + h * s.val) = _
  rw [spareId, Nat.add_comm l.val, Nat.mul_comm h s.val]

theorem focus_id (M : Nat) (s : Wide.Slot Q) (l : Fin h) :
    (Wide.code M Q h (Wide.focus s l)).val = focusId M Q h s.val l.val := by
  change M + 1 + ((Q + 1) * h + (l.val + h * s.val)) = _
  rw [focusId, Nat.add_comm l.val, Nat.mul_comm h s.val]

theorem markAt_value (R : Mask M Q) (x : Wide.Address M Q h) :
    markAt M Q h (maskBits R) (Wide.code M Q h x).val = R.mark x := by
  rcases x with a | ⟨s,l⟩ | ⟨s,l⟩
  · change markAt M Q h (maskBits R) a.val = R.initial a
    rw [markAt, ite_eq_left a.isLt]
    exact readBit_ofFn R.initial a
  · have lt : s.val * h + l.val < (Q + 1) * h := by
      calc
        _ < s.val * h + h := Nat.add_lt_add_left l.isLt _
        _ = (s.val + 1) * h := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ s.isLt
    change markAt M Q h (maskBits R) (Wide.code M Q h (Wide.spare s l)).val = true
    simp only [spare_id, spareId, markAt, ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left, ite_eq_left lt]
  · change markAt M Q h (maskBits R) (Wide.code M Q h (Wide.focus s l)).val = R.row s
    simp only [focus_id, focusId, markAt, ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left]
    rw [Nat.mul_comm s.val h, Nat.mul_add_div (Nat.zero_lt_of_lt l.isLt),
      Nat.div_eq_of_lt l.isLt, Nat.add_zero]
    exact readBit_ofFn R.row s

end

variable {A : Type} {enc : A ↪ Word} {M Q h s l id : A → Nat} {a : A → MaskCode}

@[fun_prop] theorem spareId_time (hM : ComputableInPolyTime M enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun x ↦ spareId (M x) (h x) (s x) (l x)) enc encUnary :=
  unary_add' (unary_add' hM (.const 1)) (unary_add' (unary_mul' hs hh) hl)

@[fun_prop] theorem focusId_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun x ↦ focusId (M x) (Q x) (h x) (s x) (l x)) enc encUnary :=
  unary_add' (unary_add' hM (.const 1)) (unary_add' (unary_mul' (unary_add' hQ (.const 1)) hh)
    (unary_add' (unary_mul' hs hh) hl))

@[fun_prop] theorem markAt_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc maskEncoding) (hid : ComputableInPolyTime id enc encUnary) :
    ComputableInPolyTime (fun x ↦ markAt (M x) (Q x) (h x) (a x) (id x)) enc encBool := by
  have first := unary_add' hM (.const 1)
  have offset := unary_sub' hid first
  have width := unary_mul' (unary_add' hQ (.const 1)) hh
  have slot := unary_div' (unary_sub' offset width) hh
  exact (unary_lt' hid first).ite_decide (readBit_time.comp (ha.fst'.prod hid))
    ((unary_lt' offset width).ite_decide (.const true) (readBit_time.comp (ha.snd'.prod slot)))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
