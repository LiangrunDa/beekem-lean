module

public import Proofs.BeeKEM.PPT.Frontier.Mark
public import Proofs.BeeKEM.PPT.Frontier.Reserve

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

def rebuildTable (M Q h : Nat) (a : MaskCode) (j : Nat) (names pool vs : Word) : Word :=
  let first := focusId M Q h j 0
  let next := focusId M Q h (j + 1) 0
  tab (len names) fun i ↦
    let original := left (get names i)
    if markAt M Q h a i then
      if i < first then get pool i
      else if i < next then left (right (get vs (i - first)))
      else original
    else original

private theorem before_block {h : Nat} (s t : Nat) (l : Fin h) :
    s * h + l.val < t * h ↔ s < t := by
  constructor
  · intro lt
    exact Nat.lt_of_not_ge fun ge ↦
      Nat.not_lt_of_le ((Nat.mul_le_mul_right h ge).trans (Nat.le_add_right _ _)) lt
  · intro lt
    calc
      _ < s * h + h := Nat.add_lt_add_left l.isLt _
      _ = (s + 1) * h := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right h lt

private theorem before_focus {M Q h : Nat} (s : Wide.Slot Q) (l : Fin h) (t : Nat) :
    (Wide.code M Q h (Wide.focus s l)).val < focusId M Q h t 0 ↔ s.val < t := by
  rw [focus_id]
  simpa only [focusId, Nat.add_zero, Nat.add_lt_add_iff_left] using before_block s.val t l

variable {P : Nat → Suite} {bits : Nat → Nat}

theorem rebuildTable_value (S : Setup P bits) (W : Wire P) (z : Nat) {M Q h : Nat}
    (R : Mask M Q) (j : Wide.Slot Q) (x : Draw (P z) M Q h)
    (ps : Wide.Index M Q h → (P z).PK) (vs : Fin h → Version (P z)) :
    rebuildTable M Q h (maskBits R) j.val (namesCode S W z x) (publicCode W z ps)
      (pathCode W z vs) = publicCode W z (Wide.allKeys (Wide.Select.rebuild R j x ps vs)) := by
  simp only [rebuildTable, namesCode, len_arr, publicCode]
  apply tab_eq
  intro i
  obtain ⟨a, rfl⟩ := (Wide.code M Q h).surjective i
  simp only [markAt_value, get_arr, Wide.allKeys, Equiv.symm_apply_apply,
    pairCode, left_pair, Wide.Select.rebuild, fromSlot]
  by_cases on : R.mark a = true
  · rw [ite_eq_left on, ite_eq_left on]
    rcases a with u | ⟨s,l⟩ | ⟨s,l⟩
    · have early : (Wide.code M Q h (Wide.init u)).val < focusId M Q h j.val 0 := by
        rw [init_id]
        exact lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)
      unfold Wide.init at early
      rw [ite_eq_left early]
      rfl
    · have early : (Wide.code M Q h (Wide.spare s l)).val < focusId M Q h j.val 0 := by
        rw [spare_id]
        exact Nat.add_lt_add_left
          (((before_block _ _ l).mpr s.isLt).trans_le (Nat.le_add_right _ _)) _
      unfold Wide.spare at early
      rw [ite_eq_left early]
      rfl
    · have earlier := before_focus (M := M) s l j.val
      have within := before_focus (M := M) s l (j.val + 1)
      unfold Wide.focus at earlier within
      rw [Wide.use]
      by_cases old : s < j
      · rw [ite_eq_left (earlier.mpr old), ite_eq_left old]
        rfl
      rw [ite_eq_right (mt earlier.mp old), ite_eq_right old]
      by_cases same : s = j
      · subst s
        have off : (Wide.code M Q h (Wide.focus j l)).val - focusId M Q h j.val 0 = l.val := by
          rw [focus_id]
          simp [focusId, ← Nat.add_assoc]
        unfold Wide.focus at off
        rw [ite_eq_left (within.mpr (Nat.lt_succ_self _)), ite_eq_left rfl, off,
          pathCode, get_arr, versionCode, right_pair, left_pair]
        rfl
      · have gt : j < s := lt_of_le_of_ne (not_lt.mp old) (Ne.symm same)
        have late : ¬s.val < j.val + 1 := Nat.not_lt_of_le gt
        rw [ite_eq_right (mt within.mp late), ite_eq_right same]
        rfl
  · rw [ite_eq_right on, ite_eq_right on]
    rfl

@[fun_prop] theorem rebuildTable_time {A : Type} {enc : A ↪ Word}
    {M Q h j : A → Nat} {a : A → MaskCode} {names pool vs : A → Word}
    (hM : ComputableInPolyTime M enc encUnary) (hQ : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (ha : ComputableInPolyTime a enc maskEncoding)
    (hj : ComputableInPolyTime j enc encUnary) (hnames : ComputableInPolyTime names enc encBits)
    (hpool : ComputableInPolyTime pool enc encBits) (hvs : ComputableInPolyTime vs enc encBits) :
    ComputableInPolyTime
      (fun x ↦ rebuildTable (M x) (Q x) (h x) (a x) (j x) (names x) (pool x) (vs x))
      enc encBits := by
  unfold rebuildTable
  refine tab_time (len_time hnames) ?_
  have base := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have first := (focusId_time hM hQ hh hj (.const 0)).comp base
  have next := (focusId_time hM hQ hh (unary_add' hj (.const 1)) (.const 0)).comp base
  have bit := markAt_time (hM.comp base) (hQ.comp base) (hh.comp base) (ha.comp base) i
  have original := left_time (get_time (hnames.comp base) i)
  have current := left_time (right_time (get_time (hvs.comp base) (unary_sub' i first)))
  exact bit.ite ((unary_lt' i first).ite_decide (get_time (hpool.comp base) i)
    ((unary_lt' i next).ite_decide current original)) original

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
