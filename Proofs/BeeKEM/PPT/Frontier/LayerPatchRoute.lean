module

public import Proofs.BeeKEM.PPT.Frontier.LayerPatchCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select

def layerTrim (M Q h j i : Nat) : Nat := if i < focusId M Q h j 0 then i else 0

def layerPrior (M Q h j : Nat) (table : Word) : List Word :=
  (List.range (len table)).map fun i ↦ get table (layerTrim M Q h j i)

def layerIndexOf {α : Type} [DecidableEq α] (l : List α) (x : α) := l.idxOf x

def layerRecipient (M Q h j : Nat) (table pk : Word) : Nat :=
  let i := layerIndexOf (layerPrior M Q h j table) pk
  layerTrim M Q h j (if i < len table then i else 0)

def layerRoute (M Q h : Nat) (a : ProfileCode) (j l : Nat) (table pk : Word) : Nat :=
  let fallback := if l+1 < layerKeep a j then spareId M h j 0
    else layerRecipient M Q h j table pk
  (layerFind M Q h a j false table pk).getD fallback

section Correct

variable {P : Nat → Suite} {M Q h : Nat}

theorem layerTrim_value (j : Wide.Slot Q) (i : Wide.Index M Q h) :
    layerTrim M Q h j.val i.val = (Wide.trim j i).val := by
  obtain ⟨x,rfl⟩ := (Wide.code M Q h).surjective i
  simp only [layerTrim, Wide.trim, Equiv.symm_apply_apply]
  by_cases valid : Wide.old j x
  · rw [ite_eq_left ((prior_iff j x).mpr valid), Wide.limit_of_old j valid]
  rw [ite_eq_right (mt (prior_iff j x).mp valid)]
  rcases x with u | ⟨s,l⟩ | ⟨s,l⟩
  · exact (valid trivial).elim
  · exact (valid trivial).elim
  · change ¬s < j at valid
    rw [Wide.limit, ite_eq_right valid]
    rfl

theorem layerPrior_value (W : Wire P) (z : Nat) (j : Wide.Slot Q)
    (T : Wide.Table (P z) M Q h) :
    layerPrior M Q h j.val (publicCode W z (Wide.allKeys T)) =
      (List.ofFn (Wide.prior j T)).map (W.pk z) := by
  rw [layerPrior, publicCode, len_arr, List.map_ofFn]
  apply (encList encBits).injective
  apply tab_eq
  intro i
  rw [layerTrim_value j i, get_arr]
  simp only [Wide.allKeys, Wide.trim, Equiv.symm_apply_apply]
  rfl

private theorem layerIndexOf_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (xs : List α) (x : α) :
    layerIndexOf (xs.map f) (f x) = xs.idxOf x := by
  unfold layerIndexOf
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons]
    by_cases eq : y = x
    · subst y
      rw [List.idxOf_cons_self, List.idxOf_cons_self]
    rw [List.idxOf_cons_ne _ (f.injective.ne eq), List.idxOf_cons_ne _ eq, ih]

theorem layerRecipient_value (W : Wire P) (z : Nat) (j : Wide.Slot Q)
    (T : Wide.Table (P z) M Q h) (pk : (P z).PK) :
    layerRecipient M Q h j.val (publicCode W z (Wide.allKeys T)) (W.pk z pk) =
      (Wide.recipient j T pk).val := by
  simp only [layerRecipient, layerPrior_value, layerIndexOf_map, Wide.recipient]
  rw [← layerTrim_value, publicCode, len_arr]
  apply congrArg (layerTrim M Q h j.val)
  rw [Wide.lookup]
  by_cases hit : pk ∈ List.ofFn (Wide.prior j T)
  · have lt : (List.ofFn (Wide.prior j T)).idxOf pk < Wide.count M Q h := by
      simpa only [List.length_ofFn] using List.idxOf_lt_length_of_mem hit
    rw [ite_eq_left lt, dite_eq_left hit]
    rfl
  · rw [dite_eq_right hit, List.idxOf_of_notMem hit, List.length_ofFn, ite_eq_right (Nat.lt_irrefl _)]
    rfl

theorem layerRoute_value (W : Wire P) (z : Nat) (R : Levels.Profile M Q) (hh : 0 < h)
    (j : Wide.Slot Q) (T : Wide.Table (P z) M Q h) (l : Fin h) (pk : (P z).PK) :
    layerRoute M Q h (profileCode R) j.val l.val (publicCode W z (Wide.allKeys T)) (W.pk z pk) =
      (Levels.route R hh j T l pk).val := by
  simp only [layerRoute, layerFind_value, Bool.false_or, layerKeep_value,
    layerRecipient_value, Levels.route, Wide.Select.address]
  cases Wide.Select.search j R.mark T pk with
  | some i => simp
  | none =>
    by_cases low : l.val+1 < R.keep j
    · simpa only [low, and_self, ite_true, Option.map_none, Option.getD_none] using
        (spare_id M j ⟨0,hh⟩).symm
    simp [low]

end Correct

variable {A : Type} {enc : A ↪ Word} {M Q h j i l : A → Nat}
    {a : A → ProfileCode} {table pk : A → Word}

@[fun_prop] theorem layerTrim_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ layerTrim (M x) (Q x) (h x) (j x) (i x)) enc encUnary :=
  (unary_lt' hi (focusId_time hM hQ hh hj (.const 0))).ite_decide hi (.const 0)

@[fun_prop] theorem layerPrior_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (ht : ComputableInPolyTime table enc encBits) :
    ComputableInPolyTime (fun x ↦ layerPrior (M x) (Q x) (h x) (j x) (table x))
      enc (encList encBits) := by
  have base := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have idx := layerTrim_time (hM.comp base) (hQ.comp base) (hh.comp base) (hj.comp base) i
  exact mapWith (get_time (ht.comp base) idx) id' (unary_range' (len_time ht))

@[fun_prop] theorem layerRecipient_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (ht : ComputableInPolyTime table enc encBits)
    (hp : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x ↦ layerRecipient (M x) (Q x) (h x) (j x) (table x) (pk x))
      enc encUnary := by
  have pos := idxOfWithInput (layerPrior_time hM hQ hh hj ht) hp
  exact layerTrim_time hM hQ hh hj ((unary_lt' pos (len_time ht)).ite_decide pos (.const 0))

@[fun_prop] theorem layerRoute_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding) (hj : ComputableInPolyTime j enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) (ht : ComputableInPolyTime table enc encBits)
    (hp : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x ↦ layerRoute (M x) (Q x) (h x) (a x) (j x) (l x)
      (table x) (pk x)) enc encUnary := by
  have found := layerFind_time hM hQ hh ha hj (.const false) ht hp
  have low := unary_lt' (unary_add' hl (.const 1)) (layerKeep_time ha hj)
  have spare := spareId_time hM hh hj (.const 0)
  exact optionGetDWithInput found (low.ite_decide spare (layerRecipient_time hM hQ hh hj ht hp))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
