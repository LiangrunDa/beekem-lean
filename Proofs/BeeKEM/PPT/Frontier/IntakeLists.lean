module

public import Proofs.BeeKEM.PPT.Frontier.IntakeShuffle
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Cslib Turing.MultiTapeTM ComputableInPolyTime

def splice (extra : Bool) (w : Word × Word × Word) : Word × Word :=
  let offset := extra.toNat
  let x := w.2.1
  let y := w.2.2
  (tab (len x) fun j ↦ if readBit w.1 j then get y (j + offset) else get x j,
   tab (len y) fun j ↦ if j < offset then get y j else
     if readBit w.1 (j - offset) then get x (j - offset) else get y j)

theorem splice_time (extra : Bool) :
    ComputableInPolyTime (splice extra) (encProd encBits (encProd encBits encBits))
      (encProd encBits encBits) := by
  let arrays := encProd encBits encBits
  let input := encProd encBits arrays
  have p := ComputableInPolyTime.snd encBits arrays
  have a := ComputableInPolyTime.fst input encUnary
  have j := ComputableInPolyTime.snd input encUnary
  have x := a.snd'.fst'
  have y := a.snd'.snd'
  have up := unary_add' j (.const extra.toNat)
  have down := unary_sub' j (.const extra.toNat)
  have left := readBit_time.comp (a.fst'.prod j)
  have right := readBit_time.comp (a.fst'.prod down)
  have first := unary_lt' j (.const extra.toNat)
  exact (tab_time (len_time p.fst') (left.ite (get_time y up) (get_time x j))).prod
    (tab_time (len_time p.snd') (first.ite_decide (get_time y j)
      (right.ite (get_time x down) (get_time y j))))

variable {α ι : Type} {N : Nat}

theorem splice_code (e : ι ≃ Fin N) (c : α → Word) (cut : Fin N → Bool) (m : Word)
    (mask : ∀ j : Fin N, readBit m j.val = cut j) (p : (ι → α) × (Fin N → α)) :
    let v := exchangeAlong e cut p
    splice false (m,arr (fun j ↦ c (p.1 (e.symm j))),arr (fun j ↦ c (p.2 j))) =
      (arr (fun j ↦ c (v.1 (e.symm j))),arr (fun j ↦ c (v.2 j))) := by
  simp only [splice, len_arr, Bool.toNat_false, Nat.add_zero, Nat.sub_zero,
    Nat.not_lt_zero, ite_false]
  apply Prod.ext <;> apply tab_eq <;> intro j <;>
    simp only [mask, get_arr, exchangeAlong, exchange, Function.comp_apply,
      Equiv.apply_symm_apply, apply_ite c]

theorem splice_code_succ (e : ι ≃ Fin N) (c : α → Word) (cut : Fin N → Bool) (m : Word)
    (mask : ∀ j : Fin N, readBit m j.val = cut j) (p : (ι → α) × (Fin (N+1) → α)) :
    let v := exchangeAlongSucc e cut p
    splice true (m,arr (fun j ↦ c (p.1 (e.symm j))),arr (fun j ↦ c (p.2 j))) =
      (arr (fun j ↦ c (v.1 (e.symm j))),arr (fun j ↦ c (v.2 j))) := by
  simp only [splice, len_arr, Bool.toNat_true]
  apply Prod.ext
  · apply tab_eq
    intro j
    rw [mask, get_arr, ← Fin.val_succ, get_arr]
    simp only [exchangeAlongSucc, exchangeSucc, Function.comp_apply,
      Equiv.apply_symm_apply, apply_ite c]
  · apply tab_eq
    intro j
    cases j using Fin.cases with
    | zero =>
      rw [get_arr, ite_eq_left (by simp)]
      rfl
    | succ i =>
      rw [get_arr, Fin.val_succ, Nat.add_sub_cancel, mask, get_arr, ite_eq_right (by omega)]
      simp only [exchangeAlongSucc, exchangeSucc, Fin.cons_succ, Function.comp_apply, apply_ite c]

theorem readBit_initial {M : Nat} (f : Fin M → Bool) (j : Nat) :
    readBit (List.ofFn f) j = if h : j < M then f ⟨j,h⟩ else false := by
  split
  · rename_i lt
    exact readBit_ofFn f ⟨j,lt⟩
  · rename_i miss
    exact List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt miss)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
