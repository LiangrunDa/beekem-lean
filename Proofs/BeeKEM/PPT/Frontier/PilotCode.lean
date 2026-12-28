module

public import Proofs.BeeKEM.PPT.Frontier.PilotBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

def replaceCode (M : Nat) (ids pk sk src : Word) : Word :=
  let draw := left (left (left src))
  let names := left draw
  let rows := right draw
  let fresh := tab (len names) fun j ↦
    if j < M+1 then pair (get pk j) (get sk j) else get names j
  let tagged := tab (len rows) fun j ↦
    let row := get rows j
    pair (pair (get ids j) (right (left row))) (right row)
  pair (pair (pair (pair fresh tagged) (right (left (left src)))) (right (left src))) (right src)

@[fun_prop] theorem replaceCode_time {A : Type} {enc : A ↪ Word} {M : A → Nat}
    {ids pk sk src : A → Word} (hm : ComputableInPolyTime M enc encUnary)
    (hi : ComputableInPolyTime ids enc encBits) (hp : ComputableInPolyTime pk enc encBits)
    (hs : ComputableInPolyTime sk enc encBits) (hx : ComputableInPolyTime src enc encBits) :
    ComputableInPolyTime (fun a ↦ replaceCode (M a) (ids a) (pk a) (sk a) (src a)) enc encBits := by
  have draw := left_time (left_time (left_time hx))
  have names := left_time draw
  have rows := right_time draw
  have a := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have early := unary_lt' j (unary_add' (hm.comp a) (.const 1))
  have entry := pair_time (get_time (hp.comp a) j) (get_time (hs.comp a) j)
  have row := get_time (rows.comp a) j
  dsimp only [replaceCode]
  refine pair_time (pair_time (pair_time (pair_time (tab_time (len_time names) ?_)
    (tab_time (len_time rows) ?_)) (right_time (left_time (left_time hx))))
    (right_time (left_time hx))) (right_time hx)
  · exact early.ite_decide entry (get_time (names.comp a) j)
  · exact pair_time (pair_time (get_time (hi.comp a) j) (right_time (left_time row))) (right_time row)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

section

variable {M Q h : Nat} (z : Nat) (ids : Wide.Slot Q → (P z).PK)
    (pk : User M → (P z).PK) (sk : User M → (P z).SK) (x : Draw (P z) M Q h)

private theorem names_value (S : Setup P bits) (W : Wire P) :
    (tab (len (namesCode S W z x)) fun j ↦
      if j < M+1 then pair (get (publicCode W z pk) j) (get (arr fun u ↦ message S z (sk u)) j)
      else get (namesCode S W z x) j) = namesCode S W z (graft ids pk sk x) := by
  simp only [namesCode, len_arr]
  apply tab_eq
  intro j
  obtain ⟨a,rfl⟩ := (Wide.code M Q h).surjective j
  rw [get_arr, Equiv.symm_apply_apply]
  cases a with
  | inl u =>
    rw [show (Wide.code M Q h (.inl u)).val = u.val from rfl, ite_eq_left u.isLt,
      publicCode, get_arr, get_arr]
    rfl
  | inr a =>
    have high : M+1 ≤ (Wide.code M Q h (.inr a)).val := Nat.le_add_right _ _
    rw [ite_eq_right high.not_gt]
    rfl

private theorem rows_value (p : Inputs S W m q r) :
    (tab (len (tapesCode p z x)) fun j ↦
      let row := get (tapesCode p z x) j
      pair (pair (get (publicCode W z ids) j) (right (left row))) (right row)) =
        tapesCode p z (graft ids pk sk x) := by
  simp only [tapesCode, len_arr, publicCode]
  apply tab_eq
  intro j
  rw [get_arr, get_arr, left_pair, right_pair, right_pair]
  rfl

end

theorem replaceCode_value (p : Inputs S W m q r) (z : Nat)
    (ids : Wide.Slot (q z) → (P z).PK) (pk : User (m z) → (P z).PK)
    (sk : User (m z) → (P z).SK) (w : Plain.Tapes P bits m q (Varying.height q) z) :
    replaceCode (m z) (publicCode W z ids) (publicCode W z pk)
      (arr fun j ↦ message S z (sk j)) (p.reserve.code z w) =
      p.reserve.code z (implant ids pk sk w) := by
  simp only [reserve_value, replaceCode, left_pair, right_pair]
  rw [names_value z ids pk sk w.1.1.1 S W, rows_value z ids pk sk w.1.1.1 p]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot
