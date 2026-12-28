module

public import Proofs.BeeKEM.PPT.Frontier.CopyProfile
public import Proofs.BeeKEM.PPT.Frontier.CopyPutBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Neighborhood (Coord)

def slotIndex (M a : Nat) : Nat := a - (M+1)

def slotId (M Q H a : Nat) : Nat :=
  if a < M+1 then a else focusId M Q H (slotIndex M a) 0

section
variable {M Q H : Nat}

theorem slotIndex_value (c : Coord M Q) :
    slotIndex M (finSumFinEquiv c).val = (index c).val := by
  cases c with
  | inl x => exact Nat.sub_eq_zero_of_le x.isLt.le
  | inr j => exact Nat.add_sub_cancel_left (M+1) j.val

theorem slotId_value (hh : 0 < H) (c : Coord M Q) :
    slotId M Q H (finSumFinEquiv c).val = (Wide.code M Q H (location hh c)).val := by
  rw [slotId,slotIndex_value]
  cases c with
  | inl x =>
    change (if x.val < M+1 then x.val else _) = _
    rw [ite_eq_left x.isLt]
    rfl
  | inr j =>
    change (if M+1+j.val < M+1 then _ else _) = _
    rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right _ _))]
    exact (focus_id M j ⟨0,hh⟩).symm

end

variable {A : Type} {enc : A ↪ Word} {M Q H a : A → Nat}

@[fun_prop] theorem slotIndex_time (hM : ComputableInPolyTime M enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x ↦ slotIndex (M x) (a x)) enc encUnary :=
  unary_sub' ha (unary_add' hM (.const 1))

@[fun_prop] theorem slotId_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hH : ComputableInPolyTime H enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x ↦ slotId (M x) (Q x) (H x) (a x)) enc encUnary :=
  (unary_lt' ha (unary_add' hM (.const 1))).ite_decide ha
    (focusId_time hM hQ hH (slotIndex_time hM ha) (.const 0))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
