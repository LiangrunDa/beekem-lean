module

public import Proofs.BeeKEM.PPT.Frontier.CopyMix
public import Proofs.BeeKEM.PPT.Frontier.CopyClient
public import Proofs.BeeKEM.PPT.Frontier.CopyActor
public import Proofs.BeeKEM.PPT.Frontier.CopySlotId

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Neighborhood (Coord)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {A : Type} {enc : A ↪ Word}

def bankRow (M Q H i : Nat) (s : Word) : Word :=
  right (get (left (left (left (left s)))) (slotId M Q H i))

def mixCode (M Q H d : Nat) (s t : Word) : Word :=
  tab (seats M Q) fun i ↦ bankRow M Q H i (if i < d then t else s)

section

variable {M Q H i d : A → Nat} {s t : A → Word}

@[fun_prop] theorem bankRow_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hH : ComputableInPolyTime H enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun a ↦ bankRow (M a) (Q a) (H a) (i a) (s a)) enc encBits :=
  right_time (get_time (left_time (left_time (left_time (left_time hs))))
    (slotId_time hM hQ hH hi))

@[fun_prop] theorem mixCode_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hH : ComputableInPolyTime H enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hs : ComputableInPolyTime s enc encBits)
    (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ mixCode (M a) (Q a) (H a) (d a) (s a) (t a)) enc encBits := by
  have n := unary_add' (unary_add' hM (.const 1)) (unary_add' hQ (.const 1))
  have base := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have src := (unary_lt' i (hd.comp base)).ite_decide (ht.comp base) (hs.comp base)
  exact tab_time (f := fun a j ↦ bankRow (M a) (Q a) (H a) j (if j < d a then t a else s a))
    n (bankRow_time (hM.comp base) (hQ.comp base) (hH.comp base) i src)

end

theorem bankRow_value (p : Inputs S W m q r) (z : Nat) (c : Coord (m z) (q z))
    (s : Plain.Tapes P bits m q (Varying.height q) z) :
    bankRow (m z) (q z) (Varying.height q z) (finSumFinEquiv c).val (p.reserve.code z s) =
      message S z (bank (Varying.positive q z) s.1.1.1 c) := by
  simp only [bankRow, reserve_value, left_pair, slotId_value (Varying.positive q z),
    namesCode, get_arr, Equiv.symm_apply_apply, pairCode, right_pair]
  cases c <;> rfl

theorem mixCode_value (p : Inputs S W m q r) (z d : Nat)
    (s t : Plain.Tapes P bits m q (Varying.height q) z) :
    mixCode (m z) (q z) (Varying.height q z) d (p.reserve.code z s) (p.reserve.code z t) =
      encode S z (tableFor (Varying.positive q z) d s t) := by
  unfold mixCode encode
  apply tab_eq
  intro i
  obtain ⟨c,rfl⟩ := finSumFinEquiv.surjective i
  simp only [Equiv.symm_apply_apply, tableFor, mix]
  split <;> exact bankRow_value p z c _

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
