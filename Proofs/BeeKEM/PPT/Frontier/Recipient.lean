module

public import Proofs.BeeKEM.PPT.Frontier.Table

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select

def findRecipient (M Q h : Nat) (a : MaskCode) (j : Nat) (table pk : Word) : Option Nat :=
  (List.range (len table)).find? fun i ↦
    decide (i < focusId M Q h j 0) && (!readBit a.2 j || markAt M Q h a i) &&
      decide (get table i = pk)

def eligibleKey (M Q h : Nat) (a : MaskCode) (j : Nat) (table pk : Word) : Bool :=
  (findRecipient M Q h a j table pk).isSome

def routeKey (M Q h : Nat) (a : MaskCode) (j : Nat) (table pk : Word) : Nat :=
  (findRecipient M Q h a j table pk).getD (spareId M h j 0)

theorem prior_iff {M Q h : Nat} (j : Wide.Slot Q) (x : Wide.Address M Q h) :
    (Wide.code M Q h x).val < focusId M Q h j.val 0 ↔ Wide.old j x := by
  rcases x with u | ⟨s,l⟩ | ⟨s,l⟩
  · exact iff_of_true (lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)) trivial
  · have lt := (finProdFinEquiv (s, l)).isLt
    exact iff_of_true (Nat.add_lt_add_left (lt.trans_le (Nat.le_add_right _ _)) _) trivial
  · change (Wide.code M Q h (Wide.focus s l)).val < focusId M Q h j.val 0 ↔ s.val < j.val
    have pos := Nat.zero_lt_of_lt l.isLt
    simp only [focus_id, focusId, Nat.add_zero, Nat.add_lt_add_iff_left]
    rw [← Nat.div_lt_iff_lt_mul pos, Nat.mul_comm s.val h,
      Nat.mul_add_div pos, Nat.div_eq_of_lt l.isLt, Nat.add_zero]

private theorem range_ids (n : Nat) :
    List.range n = (List.ofFn (id : Fin n → Fin n)).map Fin.val := by
  refine List.ext_getElem (by simp) ?_
  intro i _ _
  simp

variable {P : Nat → Suite}

theorem findRecipient_value (W : Wire P) (z : Nat) {M Q h : Nat} (R : Mask M Q)
    (j : Wide.Slot Q) (T : Wide.Table (P z) M Q h) (pk : (P z).PK) :
    findRecipient M Q h (maskBits R) j.val (publicCode W z (Wide.allKeys T)) (W.pk z pk) =
      (Wide.Select.search j (R.allow j) T pk).map Fin.val := by
  rw [findRecipient, publicCode, len_arr, range_ids, List.find?_map, Wide.Select.search]
  apply congrArg (Option.map Fin.val)
  apply congrArg (fun f ↦ (List.ofFn id).find? f)
  funext i
  obtain ⟨x, rfl⟩ := (Wide.code M Q h).surjective i
  rw [Bool.eq_iff_iff, Wide.Select.usable_iff]
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, and_assoc, prior_iff,
    markAt_value, get_arr, Wide.allKeys, Equiv.symm_apply_apply, (W.pk z).injective.eq_iff]
  simp only [maskBits, readBit_ofFn, Mask.allow]

theorem eligibleKey_value (W : Wire P) (z : Nat) {M Q h : Nat} (R : Mask M Q)
    (j : Wide.Slot Q) (T : Wide.Table (P z) M Q h) (pk : (P z).PK) :
    eligibleKey M Q h (maskBits R) j.val (publicCode W z (Wide.allKeys T)) (W.pk z pk) =
      Wide.Select.eligible R j T pk := by
  rw [eligibleKey, findRecipient_value, Option.isSome_map, Wide.Select.eligible]

theorem routeKey_value (W : Wire P) (z : Nat) {M Q h : Nat} (R : Mask M Q) (hh : 0 < h)
    (j : Wide.Slot Q) (T : Wide.Table (P z) M Q h) (pk : (P z).PK) :
    routeKey M Q h (maskBits R) j.val (publicCode W z (Wide.allKeys T)) (W.pk z pk) =
      (Wide.Select.route R hh j T pk).val := by
  rw [routeKey, findRecipient_value, Wide.Select.route, Wide.Select.eligible, Wide.Select.address]
  cases Wide.Select.search j (R.allow j) T pk with
  | some i => rfl
  | none => exact (spare_id M j ⟨0, hh⟩).symm

variable {A : Type} {enc : A ↪ Word} {M Q h j : A → Nat} {a : A → MaskCode}
    {table pk : A → Word}

@[fun_prop] theorem findRecipient_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc maskEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (ht : ComputableInPolyTime table enc encBits) (hp : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x ↦ findRecipient (M x) (Q x) (h x) (a x) (j x) (table x) (pk x))
      enc (encSilentOption encUnary) := by
  have base := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have old := unary_lt' i ((focusId_time hM hQ hh hj (.const 0)).comp base)
  have row := readBit_time.comp (ha.snd'.prod hj)
  have mark := markAt_time (hM.comp base) (hQ.comp base) (hh.comp base) (ha.comp base) i
  have allow := bool_or' (bool_not.comp (row.comp base)) mark
  have hit := (get_time (ht.comp base) i).decide_eq' (hp.comp base)
  exact findWith (bool_and' (bool_and' old allow) hit) id' (unary_range' (len_time ht))

@[fun_prop] theorem eligibleKey_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc maskEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (ht : ComputableInPolyTime table enc encBits) (hp : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x ↦ eligibleKey (M x) (Q x) (h x) (a x) (j x) (table x) (pk x))
      enc encBool :=
  optionIsSome (findRecipient_time hM hQ hh ha hj ht hp)

@[fun_prop] theorem routeKey_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc maskEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (ht : ComputableInPolyTime table enc encBits) (hp : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x ↦ routeKey (M x) (Q x) (h x) (a x) (j x) (table x) (pk x))
      enc encUnary :=
  optionGetDWithInput (findRecipient_time hM hQ hh ha hj ht hp) (spareId_time hM hh hj (.const 0))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
