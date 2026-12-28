module

public import Proofs.BeeKEM.PPT.Frontier.CopySlotId

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Neighborhood (Coord)

def slotPick (M Q a : Nat) : ProfileCode :=
  let row := fun i ↦ if a = M+1+i then 1 else 0
  ((bitTab (M+1) (fun x ↦ decide (a = x)),bitTab (Q+1) (fun i ↦ decide (0 < row i))),
    tab (Q+1) fun i ↦ unaryWord (row i))

def slotPut (M Q H a : Nat) (s b : Word) : Word :=
  let side := left s
  let src := left side
  let draw := left src
  let names := changeRow (left draw) (slotId M Q H a) b
  pair (pair (pair (pair names (right draw)) (right src)) (right side)) (right s)

section Time

variable {A : Type} {enc : A ↪ Word} {M Q H a : A → Nat} {s b : A → Word}

@[fun_prop] theorem slotPick_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x ↦ slotPick (M x) (Q x) (a x)) enc profileEncoding := by
  have base := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have users := unary_add' hM (.const 1)
  have slots := unary_add' hQ (.const 1)
  have init := (ha.comp base).decide_eq' j
  have on := (ha.comp base).decide_eq' (unary_add' (users.comp base) j)
  have row := on.ite_decide (ComputableInPolyTime.const (encOut := encUnary) 1) (.const 0)
  exact ((bitTab_time users init).prod (bitTab_time slots (unary_lt' (.const 0) row))).prod
    (tab_time slots (unaryWord_time row))

@[fun_prop] theorem slotPut_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hH : ComputableInPolyTime H enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hs : ComputableInPolyTime s enc encBits)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x ↦ slotPut (M x) (Q x) (H x) (a x) (s x) (b x)) enc encBits := by
  have side := left_time hs
  have src := left_time side
  have draw := left_time src
  have names := changeRow_time (left_time draw) (slotId_time hM hQ hH ha) hb
  exact pair_time (pair_time (pair_time (pair_time names (right_time draw)) (right_time src))
    (right_time side)) (right_time hs)

end Time

theorem slotPick_value {M Q : Nat} (c : Coord M Q) :
    slotPick M Q (finSumFinEquiv c).val = profileCode (pick c) := by
  have same (a : Coord M Q) : (finSumFinEquiv c).val = (finSumFinEquiv a).val ↔ c = a :=
    Fin.val_inj.trans finSumFinEquiv.injective.eq_iff
  have row (j : Wide.Slot Q) :
      (if (finSumFinEquiv c).val = M+1+j.val then 1 else 0) = (pick c).keep j := by
    have eq : (finSumFinEquiv c).val = M+1+j.val ↔ c = .inr j := same (.inr j)
    simp only [pick,eq]
  refine Prod.ext (Prod.ext (bitTab_value ?_) (bitTab_value ?_)) (tab_eq ?_)
  · intro x
    have eq : (finSumFinEquiv c).val = x.val ↔ c = .inl x := same (.inl x)
    change decide ((finSumFinEquiv c).val = x.val) = decide (c = .inl x)
    simp only [eq]
  · intro j
    exact congrArg (fun d ↦ decide (0 < d)) (row j)
  · intro j
    exact congrArg unaryWord (row j)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

private theorem names_put (S : Setup P bits) (W : Wire P) (z : Nat) {M Q H : Nat}
    (x : Draw (P z) M Q H) (a : Wide.Address M Q H) (b : Batch.Pair (P z)) :
    changeRow (namesCode S W z x) (Wide.code M Q H a).val (pairCode S W z b) =
      namesCode S W z (M := M) (Q := Q) (h := H) (Function.update x.1 a b,x.2) := by
  rw [namesCode,namesCode,changeRow,len_arr]
  apply tab_eq
  intro i
  obtain ⟨v,rfl⟩ := (Wide.code M Q H).surjective i
  simp only [get_arr,Fin.val_inj,Equiv.apply_eq_iff_eq,Equiv.symm_apply_apply]
  by_cases eq : v = a
  · subst v
    simp
  rw [ite_eq_right eq,Function.update_of_ne eq]

theorem slotPut_value (p : Inputs S W m q r) (z : Nat) (c : Coord (m z) (q z))
    (s : Plain.Tapes P bits m q (Varying.height q) z) (b : Batch.Pair (P z)) :
    slotPut (m z) (q z) (Varying.height q z) (finSumFinEquiv c).val (p.reserve.code z s)
      (pairCode S W z b) = p.reserve.code z (put s (location (Varying.positive q z) c) b) := by
  simp only [slotPut,reserve_value,left_pair,right_pair,slotId_value (Varying.positive q z),
    names_put]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
