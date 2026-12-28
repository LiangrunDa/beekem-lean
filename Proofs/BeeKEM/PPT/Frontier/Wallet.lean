module

public import Proofs.BeeKEM.PPT.Frontier.Reserve
public import Proofs.BeeKEM.PPT.Frontier.Mark

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits : Nat → Nat}

def bookCode (S : Setup P bits) (W : Wire P) (z : Nat) (bk : Select.Book (P z)) : Word :=
  encList encBits (bk.map (pairCode S W z))

def loadBook (M Q h : Nat) (a : MaskCode) (names : Word) : Word :=
  let ids := (List.range (len names)).filter fun i ↦ !markAt M Q h a i
  encList encBits (ids.map (get names))

private theorem ordered (M Q h : Nat) :
    List.range (Wide.count M Q h) =
      (List.ofFn (Wide.code M Q h).symm).map (fun x ↦ (Wide.code M Q h x).val) := by
  refine List.ext_getElem (by simp) ?_
  intro i _ _
  simp only [List.getElem_range, List.getElem_map, List.getElem_ofFn, Equiv.apply_symm_apply]

theorem loadBook_value (S : Setup P bits) (W : Wire P) (z : Nat) {M Q h : Nat}
    (R : Mask M Q) (x : Draw (P z) M Q h) :
    loadBook M Q h (maskBits R) (namesCode S W z x) = bookCode S W z (Select.book R x) := by
  simp only [loadBook, namesCode, len_arr, ordered, bookCode, Select.book]
  apply congrArg (encList encBits)
  generalize List.ofFn (Wide.code M Q h).symm = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.filter_cons, markAt_value, List.filterMap_cons]
    cases R.mark a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false, List.map_cons, get_arr, Equiv.symm_apply_apply, ih]

def findKey (bk pk : Word) : Option Word :=
  (list bk).find? fun t ↦ decide (left t = pk)

def knownKey (bk pk : Word) : Bool := (findKey bk pk).isSome

def lookupKey (fill bk pk : Word) : Word := ((findKey bk pk).map right).getD fill

theorem findKey_value (S : Setup P bits) (W : Wire P) (z : Nat)
    (bk : Select.Book (P z)) (pk : (P z).PK) :
    findKey (bookCode S W z bk) (W.pk z pk) =
      (bk.find? fun t ↦ decide (t.1 = pk)).map (pairCode S W z) := by
  have decode : list (bookCode S W z bk) = bk.map (pairCode S W z) :=
    (Decoder.list Decoder.bits).decode_enc _
  rw [findKey, decode, List.find?_map]
  have same : (fun t ↦ decide (left t = W.pk z pk)) ∘ pairCode S W z =
      fun t ↦ decide (t.1 = pk) := by
    funext t
    simp only [Function.comp_apply, pairCode, left_pair, (W.pk z).injective.eq_iff]
  rw [same]

theorem knownKey_value (S : Setup P bits) (W : Wire P) (z : Nat)
    (bk : Select.Book (P z)) (pk : (P z).PK) :
    knownKey (bookCode S W z bk) (W.pk z pk) = Select.known bk pk := by
  rw [knownKey, findKey_value, Bool.eq_iff_iff]
  simp [Select.known, List.mem_map]

theorem lookupKey_value (S : Setup P bits) (W : Wire P) (z : Nat) (fill : (P z).SK)
    (bk : Select.Book (P z)) (pk : (P z).PK) :
    lookupKey (message S z fill) (bookCode S W z bk) (W.pk z pk) =
      message S z (Select.lookup fill bk pk) := by
  rw [lookupKey, findKey_value, Select.lookup]
  cases bk.find? (fun t ↦ decide (t.1 = pk)) with
  | none => rfl
  | some t => exact right_pair _ _

variable {A : Type} {enc : A ↪ Word} {M Q h : A → Nat} {a : A → MaskCode}
    {names fill bk pk : A → Word}

@[fun_prop] theorem loadBook_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc maskEncoding)
    (hnames : ComputableInPolyTime names enc encBits) :
    ComputableInPolyTime (fun x ↦ loadBook (M x) (Q x) (h x) (a x) (names x)) enc encBits := by
  have base := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have mark := markAt_time (hM.comp base) (hQ.comp base) (hh.comp base) (ha.comp base) i
  have ids := filterWith (bool_not.comp mark) id' (unary_range' (len_time hnames))
  exact (mapWith (get_time (hnames.comp base) i) id' ids).of_enc_eq fun _ ↦ rfl

@[fun_prop] theorem findKey_time (hbk : ComputableInPolyTime bk enc encBits)
    (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x ↦ findKey (bk x) (pk x)) enc (encSilentOption encBits) := by
  have rows := (Decoder.list Decoder.bits).computableInPolyTime.comp hbk
  have row := ComputableInPolyTime.snd encBits encBits
  have key := ComputableInPolyTime.fst encBits encBits
  exact findWith ((left_time row).decide_eq' key) hpk rows

@[fun_prop] theorem knownKey_time (hbk : ComputableInPolyTime bk enc encBits)
    (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x ↦ knownKey (bk x) (pk x)) enc encBool :=
  optionIsSome (findKey_time hbk hpk)

@[fun_prop] theorem lookupKey_time (hfill : ComputableInPolyTime fill enc encBits)
    (hbk : ComputableInPolyTime bk enc encBits) (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x ↦ lookupKey (fill x) (bk x) (pk x)) enc encBits :=
  optionGetDWithInput (optionMapWithInput (f := fun _ ↦ right)
    (findKey_time hbk hpk) (right_time (ComputableInPolyTime.snd enc encBits))) hfill

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
