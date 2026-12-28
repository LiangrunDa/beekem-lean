module

public import Proofs.BeeKEM.PPT.Frontier.LayerView

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select

def layerFind (M Q h : Nat) (a : ProfileCode) (j : Nat) (free : Bool) (table pk : Word) :
    Option Nat :=
  (List.range (len table)).find? fun i ↦
    decide (i < focusId M Q h j 0) && (free || layerMark M Q h a i) &&
      decide (get table i = pk)

def layerEligible (M Q h : Nat) (a : ProfileCode) (op l : Nat) (table pk : Word) : Bool :=
  let j := rowSlot Q op
  (layerFind M Q h a j (decide (layerKeep a j ≤ l+1)) table pk).isSome

private theorem range_codes (n : Nat) :
    List.range n = (List.ofFn (id : Fin n → Fin n)).map Fin.val := by
  refine List.ext_getElem (by simp) ?_
  intro i _ _
  simp

variable {P : Nat → Suite}

theorem layerFind_value (W : Wire P) (z : Nat) {M Q h : Nat} (R : Levels.Profile M Q)
    (j : Wide.Slot Q) (free : Bool) (T : Wide.Table (P z) M Q h) (pk : (P z).PK) :
    layerFind M Q h (profileCode R) j.val free (publicCode W z (Wide.allKeys T)) (W.pk z pk) =
      (Wide.Select.search j (fun x ↦ free || R.mark x) T pk).map Fin.val := by
  rw [layerFind, publicCode, len_arr, range_codes, List.find?_map, Wide.Select.search]
  apply congrArg (Option.map Fin.val)
  apply congrArg (fun f ↦ (List.ofFn id).find? f)
  funext i
  obtain ⟨x,rfl⟩ := (Wide.code M Q h).surjective i
  rw [Bool.eq_iff_iff, Wide.Select.usable_iff]
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, and_assoc, prior_iff,
    layerMark_value, get_arr, Wide.allKeys, Equiv.symm_apply_apply, (W.pk z).injective.eq_iff]

theorem layerEligible_value (W : Wire P) (z : Nat) {M Q h : Nat} (R : Levels.Profile M Q)
    (T : Wide.Table (P z) M Q h) (op l : Nat) (pk : (P z).PK) :
    layerEligible M Q h (profileCode R) op l (publicCode W z (Wide.allKeys T)) (W.pk z pk) =
      Levels.check R T op l pk := by
  simp only [layerEligible, rowSlot_value, layerKeep_value, layerFind_value, Option.isSome_map]
  rfl

variable {A : Type} {enc : A ↪ Word} {M Q h j op l : A → Nat} {a : A → ProfileCode}
    {free : A → Bool} {table pk : A → Word}

@[fun_prop] theorem layerFind_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (hf : ComputableInPolyTime free enc encBool)
    (ht : ComputableInPolyTime table enc encBits) (hp : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x ↦ layerFind (M x) (Q x) (h x) (a x) (j x) (free x)
      (table x) (pk x)) enc (encSilentOption encUnary) := by
  have base := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have old := unary_lt' i ((focusId_time hM hQ hh hj (.const 0)).comp base)
  have mark := layerMark_time (hM.comp base) (hQ.comp base) (hh.comp base) (ha.comp base) i
  have allow := bool_or' (hf.comp base) mark
  have hit := (get_time (ht.comp base) i).decide_eq' (hp.comp base)
  exact findWith (bool_and' (bool_and' old allow) hit) id' (unary_range' (len_time ht))

@[fun_prop] theorem layerEligible_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding) (hop : ComputableInPolyTime op enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary)
    (ht : ComputableInPolyTime table enc encBits) (hp : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x ↦ layerEligible (M x) (Q x) (h x) (a x) (op x) (l x)
      (table x) (pk x)) enc encBool := by
  have slot := rowSlot_time hQ hop
  have free := unary_le' (layerKeep_time ha slot) (unary_add' hl (.const 1))
  exact optionIsSome (layerFind_time hM hQ hh ha slot free ht hp)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
