module

public import Proofs.BeeKEM.PPT.Frontier.PilotFlag

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Wide.Select

def once (M Q l j : Nat) (f : Nat → Word) : Word :=
  let zero := List.replicate (span M Q) false
  if j < l then
    if allBelow j (fun i ↦ !decide (f i = f j)) then f j else zero
  else zero

theorem once_time {A : Type} {enc : A ↪ Word} {M Q l j : A → Nat} {f : A → Nat → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hf : ComputableInPolyTime (fun a : A × Nat ↦ f a.1 a.2) (encProd enc encUnary) encBits) :
    ComputableInPolyTime (fun a ↦ once (M a) (Q a) (l a) (j a) (f a)) enc encBits := by
  have size := unary_add' (unary_add' (unary_add' hm (.const 1))
    (unary_add' hq (.const 1))) (.const 1)
  have zero := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.replicate size (.const false))
  have current := hf.comp (id'.prod hj)
  have earlier := allBelow_time (f := fun a i ↦ !decide (f a i = f a (j a))) hj
    (bool_not.comp (hf.decide_eq' (current.comp (ComputableInPolyTime.fst enc encUnary))))
  exact (unary_lt' hj hl).ite_decide (earlier.ite current zero) zero

theorem once_value {M Q l : Nat} (j : Nat) (f : Nat → Word) (v : Fin l → Option (Mask M Q))
    (ok : ∀ i : Fin l, f i.val = word (v i)) : once M Q l j f = word (unique v j) := by
  by_cases lt : j < l
  · have first : allBelow j (fun i ↦ !decide (f i = f j)) = true ↔ New v ⟨j,lt⟩ := by
      simp only [allBelow_iff,Bool.not_eq_true',decide_eq_false_iff_not,New]
      constructor
      · intro fresh i before eq
        apply fresh ⟨i.val,before⟩
        exact (ok i).trans ((congrArg word eq).trans (ok ⟨j,lt⟩).symm)
      intro fresh i eq
      let a : Fin l := ⟨i.val,i.isLt.trans lt⟩
      exact fresh a i.isLt ((word_injective M Q)
        ((ok a).symm.trans (eq.trans (ok ⟨j,lt⟩))))
    rw [once,unique,ite_eq_left lt,dite_eq_left lt]
    by_cases new : New v ⟨j,lt⟩
    · rw [ite_eq_left (first.mpr new),ite_eq_left new]
      exact ok ⟨j,lt⟩
    rw [ite_eq_right (mt first.mp new),ite_eq_right new,none_word]
  rw [once,unique,ite_eq_right lt,dite_eq_right lt,none_word]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot
